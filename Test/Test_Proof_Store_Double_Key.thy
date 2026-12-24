theory Test_Proof_Store_Double_Key
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

text \<open>
  The proof store's two keys: the proof id and the goal hash.  Numbered as in
  ai-artifacts/PROOF_STORE_DOUBLE_KEY_PLAN.md section 4; the lookup (L), the MePo
  cache (P), the method \<open>stored_proof\<close> (M) and tests 16d-16h and 19d come from
  ai-artifacts/PROOF_REPLAY_PLAN.md section 5.  Every assertion that
  scans the store file is deliberate: the write funnel skips silently on an
  unwritable directory, and a test that only asks memory would pass vacuously.
\<close>

declare [[enable_proof_store = true]]

ML \<open>
structure F = Proof_Store_Format
structure S = Phi_Proof_Store

val thy = \<^theory>
val ctxt = \<^context>
val path = S.store_path thy

fun frames () = if File.is_file path then rev (F.scan_file cons path []) else []
(*BinPrimIO.openVector reads one byte per chunk, so a scan of it crosses every chunk boundary*)
fun stream_of s =
  BinIO.mkInstream (BinIO.StreamIO.mkInstream (BinPrimIO.openVector (Byte.stringToBytes s),
                                               Word8Vector.fromList []))
fun puts_of id =
  map_filter (fn F.PUT (r as {id = id', ...}) => if id' = id then SOME r else NONE | _ => NONE)
             (frames ())
fun tombs_of id = length (filter (fn F.TOMB i => i = id | _ => false) (frames ()))
fun assert b msg = if b then () else error ("FAIL: " ^ msg)

val t1 = S.times_of_ms (100, 100)
val t2 = S.times_of_ms (200, 200)
val t3 = S.times_of_ms (300, 300)
fun digest s = Hasher.string s

(*the two legacy frame layouts, as old binaries wrote them: tag 1 (pre-hash)
  and tag 3 (single time), both decoded forever*)
local structure P = MessagePackBytesIO.Pack in
fun tag1_payload (id, time_ms, proof) =
  let val outs = BytesIO.mkOutstream ()
   in P.packPair (P.packInt, P.packTuple3 (P.packString, P.packInt, P.packString))
        (1, (id, time_ms, proof)) outs;
      BytesIO.toString outs
  end
fun tag3_payload (id, hash, time_ms, proof) =
  let val outs = BytesIO.mkOutstream ()
   in P.packPair (P.packInt, P.packTuple4 (P.packString, P.packOption P.packWord64, P.packInt, P.packString))
        (3, (id, hash, time_ms, proof)) outs;
      BytesIO.toString outs
  end
end
\<close>

section \<open>Format layer: tests 1-3\<close>

ML \<open>
(*1: tag 4 round trip at both ends of the digest range, and without a hash*)
val _ = List.app (fn r =>
          (assert (F.decode_record (F.encode_record r) = r) "test1 round trip";
           assert (String.sub (F.encode_record r, 1) = Char.chr 4) "test1 tag byte"))
        [F.PUT {id = "a", hash = SOME 0w0, cpu_ms = 5, wall_ms = 6, proof = "p"},
         F.PUT {id = "a", hash = SOME (Word64.notb 0w0), cpu_ms = 5, wall_ms = 6, proof = "p"},
         F.PUT {id = "a", hash = NONE, cpu_ms = 5, wall_ms = 6, proof = "p"}]

(*2: a tag 1 payload decodes to a record without a hash, its single ms in both fields*)
val _ = assert (F.decode_record (tag1_payload ("x", 7, "q"))
                = F.PUT {id = "x", hash = NONE, cpu_ms = 7, wall_ms = 7, proof = "q"}) "test2 tag 1"

(*2b: a tag 3 payload decodes with its single ms in both fields, hash kept*)
val h2b = digest "goal 2b"
val _ = assert (F.decode_record (tag3_payload ("x", SOME h2b, 8, "q"))
                = F.PUT {id = "x", hash = SOME h2b, cpu_ms = 8, wall_ms = 8, proof = "q"}) "test2b tag 3"

(*3: a mixed buffer scans in file order*)
val r3 = F.PUT {id = "y", hash = SOME (digest "y"), cpu_ms = 9, wall_ms = 10, proof = "r"}
val _ = assert (rev (F.scan cons (stream_of (F.frame (tag1_payload ("x", 7, "q"))
                                              ^ F.frame (F.encode_record r3)
                                              ^ F.encode_tombstone "x")) [])
                = [F.PUT {id = "x", hash = NONE, cpu_ms = 7, wall_ms = 7, proof = "q"}, r3, F.TOMB "x"]) "test3 scan"
\<close>

section \<open>Store layer: tests 4-15\<close>

ML \<open>
val _ = S.invalidate_store thy
val hA = digest "goal A"

(*4: the frame on disk carries the hash*)
val _ = S.update_cached_proof thy {id = "k1", hash = SOME hA, rewrites = false} (t1, "pA")
val _ = assert (map #hash (puts_of "k1") = [SOME hA]) "test4 disk"

(*5: both keys hit the same record*)
val _ = assert (S.get_cached_proof thy "k1" = SOME (t1, "pA")) "test5 id"
val _ = assert (S.get_cached_proof_by_hash thy hA = SOME (t1, "pA")) "test5 hash"

(*6: a tombstone retires the id only*)
val _ = S.invalidate_proof_cache false "k1" thy
val _ = assert (S.get_cached_proof thy "k1" = NONE) "test6 id"
val _ = assert (S.get_cached_proof_by_hash thy hA = SOME (t1, "pA")) "test6 hash"

(*7: the hash entry survives a reload while the PUT frame is in the file, and
     goes with compaction*)
val _ = S.force_reload thy
val _ = assert (S.get_cached_proof_by_hash thy hA = SOME (t1, "pA")) "test7 reload"
val _ = S.compact_and_store thy
val _ = assert (null (puts_of "k1") andalso tombs_of "k1" = 0) "test7 compacted"
val _ = S.force_reload thy
val _ = assert (S.get_cached_proof_by_hash thy hA = NONE) "test7 after compaction"

(*8: compaction keeps the hash field; 9: a record without one is reachable by id*)
val hB = digest "goal B"
val _ = S.update_cached_proof thy {id = "k2", hash = SOME hB, rewrites = false} (t1, "pB")
val _ = S.update_cached_proof thy {id = "k3", hash = NONE, rewrites = false} (t1, "pC")
val _ = S.compact_and_store thy
val _ = assert (map #hash (puts_of "k2") = [SOME hB] andalso map #hash (puts_of "k3") = [NONE]) "test8 disk"
val _ = S.force_reload thy
val _ = assert (S.get_cached_proof_by_hash thy hB = SOME (t1, "pB")) "test8 reload"
val _ = assert (S.get_cached_proof thy "k3" = SOME (t1, "pC")) "test9 id"

(*10: one hash, two ids: the later write wins*)
val hC = digest "goal C"
val _ = S.update_cached_proof thy {id = "kA", hash = SOME hC, rewrites = false} (t1, "pA1")
val _ = S.update_cached_proof thy {id = "kB", hash = SOME hC, rewrites = false} (t1, "pB1")
val _ = assert (S.get_cached_proof_by_hash thy hC = SOME (t1, "pB1")) "test10"

(*11: one id, one text, two hashes and two times: both hash entries stay*)
val hD = digest "goal D"
val hD' = digest "goal D'"
val n11 = length (frames ())
val _ = S.update_cached_proof thy {id = "kD", hash = SOME hD, rewrites = false} (t1, "pD")
val _ = S.update_cached_proof thy {id = "kD", hash = SOME hD', rewrites = false} (t2, "pD")
val _ = assert (S.get_cached_proof_by_hash thy hD' = SOME (t2, "pD")) "test11 h'"
val _ = assert (S.get_cached_proof_by_hash thy hD = SOME (t1, "pD")) "test11 h"
val _ = assert (length (frames ()) = n11 + 2) "test11 two frames"

(*12: the identical write is short-circuited; 12b: a write that differs only
      in its time is not (ruling O covers the whole record)*)
val _ = S.update_cached_proof thy {id = "kD", hash = SOME hD', rewrites = false} (t2, "pD")
val _ = assert (length (frames ()) = n11 + 2) "test12 no frame"
val _ = S.update_cached_proof thy {id = "kD", hash = SOME hD', rewrites = false} (t3, "pD")
val _ = assert (length (frames ()) = n11 + 3) "test12b time-only rewrite is a frame"
val _ = assert (S.get_cached_proof_by_hash thy hD' = SOME (t3, "pD")) "test12b by_hash follows"

(*13: the conclusions of 10, 11 and 12b survive a reload: by_hash is derived
      from the record sequence, not from the current table*)
val _ = S.force_reload thy
val _ = assert (S.get_cached_proof_by_hash thy hC = SOME (t1, "pB1")) "test13 a"
val _ = assert (S.get_cached_proof_by_hash thy hD' = SOME (t3, "pD")
                andalso S.get_cached_proof_by_hash thy hD = SOME (t1, "pD")) "test13 b"
\<close>

ML \<open>
(*14: a hand-built file with a tag 1 frame, end to end*)
val _ = S.invalidate_store thy
val hE = digest "goal E"
val _ = File.write path
          (F.frame (tag1_payload ("x", 100, "px"))
           ^ F.encode_put {id = "a", hash = SOME hE, cpu_ms = 100, wall_ms = 100, proof = "pa"}
           ^ F.encode_tombstone "a")
val _ = S.force_reload thy
val _ = assert (S.get_cached_proof thy "x" = SOME (t1, "px")) "test14 x by id"
val _ = assert (S.get_cached_proof thy "a" = NONE) "test14 a tombstoned"
val _ = assert (S.get_cached_proof_by_hash thy hE = SOME (t1, "pa")) "test14 h"
val _ = S.compact_and_store thy
val _ = assert (map #hash (puts_of "x") = [NONE] andalso null (puts_of "a") andalso tombs_of "a" = 0)
               "test14 compacted"
val _ = S.force_reload thy
val _ = assert (S.get_cached_proof thy "x" = SOME (t1, "px")
                andalso S.get_cached_proof_by_hash thy hE = NONE) "test14 reload"

(*15: forgetting a hash touches neither the id nor the file*)
val hF = digest "goal F"
val _ = S.update_cached_proof thy {id = "kF", hash = SOME hF, rewrites = false} (t1, "pF")
val n15 = length (frames ())
val _ = S.invalidate_proof_cache_by_hash hF thy
val _ = assert (S.get_cached_proof_by_hash thy hF = NONE) "test15 hash gone"
val _ = assert (S.get_cached_proof thy "kF" = SOME (t1, "pF")) "test15 id stays"
val _ = assert (length (frames ()) = n15) "test15 no frame"
\<close>

section \<open>The lookup: L1-L8\<close>

text \<open>Each test runs once per access level, on a store holding only its presets.  The replay
  is a stub: "ok" replays, "slow" times out, any other text fails.\<close>

ML \<open>
val accesses = [(S.Read_Only, "Read_Only"), (S.Maintain, "Maintain"),
                (S.Maintain_And_Promote, "Maintain_And_Promote")]
val asked = Unsynchronized.ref ([] : string list)
fun stub cs (_, text) =
  (asked := ! asked @ [text];
   if text = "slow" then raise Timeout.TIMEOUT Time.zeroTime
   else if text = "ok" then SOME cs else NONE)
val cs = (ctxt, Goal.init \<^cprop>\<open>True\<close>)
val hL = digest "goal L"
(*the record that replayed, the records that failed, the texts the stub was asked for*)
fun lookup access id hash =
  let val _ = asked := []
      val (r, failed) = S.lookup_cached_proof {id = id, hash = hash, access = access} stub cs
   in (Option.map #1 r, failed, ! asked) end
(*f access name bytes, with bytes the file before the lookup*)
fun each_access presets f =
  List.app (fn (access, name) =>
    (S.invalidate_store thy;
     List.app (fn (id, hash, s) => S.update_cached_proof thy {id = id, hash = hash, rewrites = false} s)
              presets;
     f access name (File.read path)))
    accesses
fun maintains access = access <> S.Read_Only

(*L1: a hit by id writes nothing*)
val _ = each_access [("K", SOME hL, (t1, "ok"))] (fn access => fn name => fn bytes =>
  (assert (lookup access "K" (SOME hL) = (SOME (t1, "ok"), [], ["ok"])) ("L1 " ^ name);
   assert (File.read path = bytes) ("L1 untouched " ^ name)))

(*L2: a failing id, and one whose replay times out: tombstoned, or the file untouched under Read_Only*)
val _ = List.app (fn text => each_access [("K", NONE, (t1, text))] (fn access => fn name => fn bytes =>
  (assert (lookup access "K" (SOME hL) = (NONE, [(t1, text)], [text])) ("L2 " ^ text ^ " " ^ name);
   if maintains access
   then assert (tombs_of "K" = 1 andalso S.get_cached_proof thy "K" = NONE) ("L2 tombstoned " ^ name)
   else assert (File.read path = bytes andalso is_some (S.get_cached_proof thy "K"))
               ("L2 untouched " ^ name))))
  ["bad", "slow"]

(*L3: a hit by hash is written under the id only under Maintain_And_Promote*)
val _ = each_access [("other", SOME hL, (t1, "ok"))] (fn access => fn name => fn bytes =>
  (assert (lookup access "K" (SOME hL) = (SOME (t1, "ok"), [], ["ok"])) ("L3 " ^ name);
   if access = S.Maintain_And_Promote
   then assert (puts_of "K" = [{id = "K", hash = SOME hL, cpu_ms = 100, wall_ms = 100, proof = "ok"}])
               ("L3 promoted " ^ name)
   else assert (File.read path = bytes) ("L3 untouched " ^ name)))

(*L4: a failing hash entry is forgotten in memory, or kept under Read_Only; no frame either way*)
val _ = each_access [("other", SOME hL, (t1, "bad"))] (fn access => fn name => fn bytes =>
  (assert (lookup access "K" (SOME hL) = (NONE, [(t1, "bad")], ["bad"])) ("L4 " ^ name);
   assert (File.read path = bytes andalso is_some (S.get_cached_proof thy "other"))
          ("L4 untouched " ^ name);
   assert (S.get_cached_proof_by_hash thy hL = (if maintains access then NONE else SOME (t1, "bad")))
          ("L4 the hash entry " ^ name)))

(*L5: the record that failed by id is not replayed again by hash, and is answered once*)
val _ = each_access [("K", SOME hL, (t1, "bad"))] (fn access => fn name => fn bytes =>
  (assert (lookup access "K" (SOME hL) = (NONE, [(t1, "bad")], ["bad"])) ("L5 " ^ name);
   if maintains access
   then assert (tombs_of "K" = 1 andalso S.get_cached_proof_by_hash thy hL = NONE)
               ("L5 maintained " ^ name)
   else assert (File.read path = bytes andalso S.get_cached_proof_by_hash thy hL = SOME (t1, "bad"))
               ("L5 untouched " ^ name)))

(*L6: the failed records are answered in the order tried*)
val _ = each_access [("K", NONE, (t1, "bad1")), ("other", SOME hL, (t2, "bad2"))]
  (fn access => fn name => fn _ =>
    assert (lookup access "K" (SOME hL) = (NONE, [(t1, "bad1"), (t2, "bad2")], ["bad1", "bad2"]))
           ("L6 " ^ name))

(*L7: without a hash, the hash index is not asked*)
val _ = each_access [("other", SOME hL, (t1, "ok"))] (fn access => fn name => fn _ =>
  assert (lookup access "K" NONE = (NONE, [], [])) ("L7 " ^ name))
\<close>

declare [[enable_proof_store = false]]

ML \<open>
(*L8: the lookup reads whatever enable_proof_store says*)
val _ = assert (not (Config.get \<^context> S.enable_proof_store)) "L8 setup"
val _ = S.invalidate_store thy
val _ = S.update_cached_proof thy {id = "K", hash = NONE, rewrites = false} (t1, "ok")
val _ = assert (Option.map #1 (#1 (S.lookup_cached_proof {id = "K", hash = NONE, access = S.Read_Only}
                                    stub (\<^context>, snd cs)))
                = SOME (t1, "ok")) "L8 read"
\<close>

declare [[enable_proof_store = true]]

section \<open>Through \<open>auto\<close> and \<open>all_auto\<close>: tests 16-19d\<close>

text \<open>Each block below empties the store first, so that it holds under a
  partial re-evaluation as much as under a fresh one.\<close>

ML \<open>
structure Solver = Phi_Sledgehammer_Solver

fun goal_of ctxt s = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s))
fun opts {read, write} pid =
  {improved = true, async_mode = Solver.Sync,
   fact_override = Sledgehammer_Fact.no_fact_override, proof_id = pid,
   timeout = NONE, read_store = SOME read, write_store = SOME write} : Solver.options
fun run_auto flags pid ctxt st =
  let val (fut, st') = Solver.auto (opts flags pid) ctxt st in (snd (Future.join fut), st') end

(*counted by the method below: a replay the skip rule suppresses shows as a
  count that did not move*)
val replays = Unsynchronized.ref 0
\<close>

method_setup count_fail =
  \<open>Scan.succeed (fn _ => SIMPLE_METHOD (fn _ => (replays := !replays + 1; Seq.empty)))\<close>
  "count the invocation, then fail"

ML \<open>
val _ = S.invalidate_store thy
(*16: a hash hit that fails to replay writes no tombstone; the search result
     then overwrites the forgotten hash entry*)
val g16 = goal_of ctxt "(x::nat) + 0 = x"
val h16 = Hasher.goal_at 1 (ctxt, g16)
val _ = S.update_cached_proof thy {id = "other16", hash = SOME h16, rewrites = false} (t1, "(fail)[1]")
val (txt16, st16) = run_auto {read = true, write = true} (SOME "K16") ctxt g16
val _ = assert (Thm.no_prems st16) "test16 solved"
val _ = assert (tombs_of "K16" = 0 andalso tombs_of "other16" = 0) "test16 no tombstone"
val _ = assert (length (puts_of "other16") = 1) "test16 record kept"
val _ = assert (Option.map snd (S.get_cached_proof_by_hash thy h16) = SOME txt16) "test16 overwritten"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*16b: a hit by id that replays is handed back as it stands: nothing written.
      The preset has no hash while the call has one, so a stray promotion
      write would differ from it and could not be short-circuited.*)
val g16b = goal_of ctxt "(w::nat) + 0 = w"
val _ = S.update_cached_proof thy {id = "K16b", hash = NONE, rewrites = false} (t1, "(simp)[1]")
val n16b = length (frames ())
val (txt16b, st16b) = run_auto {read = true, write = true} (SOME "K16b") ctxt g16b
val _ = assert (txt16b = "(simp)[1]" andalso Thm.no_prems st16b) "test16b verbatim"
val _ = assert (length (frames ()) = n16b) "test16b no frame"
\<close>

ML \<open>
(*16d-16h: the times handed back are on this machine's clock, and their standard time is the
  record under the call's id.  timeout_scale is pinned for the call and the time conversions.*)
val tR = S.times_of_ms (4321, 8765)
val pR = "(simp)[1]"
fun at_scale scale f = Options.strict_thread_update [("timeout_scale", SOME scale)] f ()
fun run_auto_t flags pid ctxt st =
  let val (fut, st') = Solver.auto (opts flags pid) ctxt st
      val (t, text) = Future.join fut
   in (t, text, st') end
val g16d = goal_of ctxt "(s::nat) + 0 = s"
val h16d = Hasher.goal_at 1 (ctxt, g16d)

val _ = S.invalidate_store thy
(*16d: a hit by id at scale 1: the record's times; the record unchanged; no frame*)
val _ = S.update_cached_proof thy {id = "K16d", hash = NONE, rewrites = false} (tR, pR)
val n16d = length (frames ())
val (t16d, txt16d, st16d) =
  at_scale "1.0" (fn () => run_auto_t {read = true, write = true} (SOME "K16d") ctxt g16d)
val _ = assert (S.ms_of_times (at_scale "1.0" (fn () => S.standard_time t16d)) = (4321, 8765)
                andalso txt16d = pR andalso Thm.no_prems st16d) "test16d scale 1"
(*16e: the same at scale 3*)
val (t16e, txt16e, _) =
  at_scale "3.0" (fn () => run_auto_t {read = true, write = true} (SOME "K16d") ctxt g16d)
val _ = assert (S.ms_of_times t16e = (12963, 26295) andalso txt16e = pR) "test16e scale 3"
val _ = assert (S.get_cached_proof thy "K16d" = SOME (tR, pR) andalso length (frames ()) = n16d)
               "test16d-e the record unchanged, no frame"

val _ = S.invalidate_store thy
(*16f: a hit by hash, promoted, at scale 3: the times as above, and the record under the id
       is the hash's*)
val _ = S.update_cached_proof thy {id = "other16f", hash = SOME h16d, rewrites = false} (tR, pR)
val (t16f, txt16f, _) =
  at_scale "3.0" (fn () => run_auto_t {read = true, write = true} (SOME "K16f") ctxt g16d)
val _ = assert (S.ms_of_times t16f = (12963, 26295) andalso txt16f = pR) "test16f times"
val _ = assert (S.get_cached_proof thy "K16f" = SOME (tR, pR)) "test16f the record is the hash's"

val _ = S.invalidate_store thy
(*16g: a search, read off and write on, at scale 3: the record is the times' standard time*)
val (t16g, txt16g, st16g) =
  at_scale "3.0" (fn () => run_auto_t {read = false, write = true} (SOME "K16g") ctxt g16d)
val _ = assert (Thm.no_prems st16g andalso
                S.get_cached_proof thy "K16g" = SOME (at_scale "3.0" (fn () => S.standard_time t16g), txt16g))
               "test16g the search's record"

val _ = S.invalidate_store thy
(*16h: AoA's read_store = SOME true reads with enable_proof_store off*)
val _ = S.update_cached_proof thy {id = "K16h", hash = NONE, rewrites = false} (tR, pR)
val (txt16h, st16h) =
  run_auto {read = true, write = false} (SOME "K16h") (Config.put S.enable_proof_store false ctxt) g16d
val _ = assert (txt16h = pR andalso Thm.no_prems st16h) "test16h read with the option off"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*16c: read_store off reads under neither key -- the preset is reachable
      under both -- and write_store off writes nothing*)
val g16c = goal_of ctxt "(v::nat) + 0 = v"
val h16c = Hasher.goal_at 1 (ctxt, g16c)
val _ = S.update_cached_proof thy {id = "K16c", hash = SOME h16c, rewrites = false} (t1, "(simp)[1]")
val n16c = length (frames ())
val (txt16c, st16c) = run_auto {read = false, write = false} (SOME "K16c") ctxt g16c
val _ = assert (txt16c <> "(simp)[1]" andalso Thm.no_prems st16c) "test16c searched"
val _ = assert (length (frames ()) = n16c) "test16c no frame"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*17: the id fails (tombstone), the same record is not replayed again under
     the hash and is forgotten; write_store off, so no PUT follows*)
val g17 = goal_of ctxt "(y::nat) * 1 = y"
val h17 = Hasher.goal_at 1 (ctxt, g17)
val _ = S.update_cached_proof thy {id = "K17", hash = SOME h17, rewrites = false} (t1, "(fail)[1]")
val (_, st17) = run_auto {read = true, write = false} (SOME "K17") ctxt g17
val _ = assert (Thm.no_prems st17) "test17 solved"
val _ = assert (tombs_of "K17" = 1 andalso length (puts_of "K17") = 1) "test17 tombstone, no PUT"
val _ = assert (S.get_cached_proof thy "K17" = NONE) "test17 id gone"
val _ = assert (S.get_cached_proof_by_hash thy h17 = NONE) "test17 hash gone"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*17b: the skip rule seen from the positive side: the record that failed
      under the id is NOT replayed again under the hash.  count_fail is only
      known to a context taken after its method_setup.  The yardstick is one
      replay's count, measured first through the same channel, so the test
      does not depend on how often one replay invokes the method.*)
val ctxt = \<^context>
val kws = Keyword.no_major_keywords (Thy_Header.get_keywords (Proof_Context.theory_of ctxt))
val g17b = goal_of ctxt "(u::nat) * 1 = u"
val h17b = Hasher.goal_at 1 (ctxt, g17b)
val _ = replays := 0
val _ = \<^try>\<open>ignore (Solver.eval_prf_str kws 1 (S.replay_limits t1) "(count_fail)[1]" (ctxt, g17b))
                 catch Solver.Auto_Fail _ => ()\<close>
val per_replay = !replays
val _ = assert (per_replay > 0) "test17b count_fail is reached"
val _ = S.update_cached_proof thy {id = "K17b", hash = SOME h17b, rewrites = false} (t1, "(count_fail)[1]")
val _ = replays := 0
(*the search records another text under the preset id (the collision marks, under ML_debugger, would say so: test 20)*)
val (_, st17b) = run_auto {read = true, write = true} (SOME "K17b") ctxt g17b
val _ = assert (Thm.no_prems st17b) "test17b solved"
val _ = assert (!replays = per_replay) ("test17b replayed once, not twice: " ^ string_of_int (!replays))
val _ = assert (tombs_of "K17b" = 1) "test17b tombstone"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*18: the cascade.  K18a holds G1's proof; G0 arrives under K18a, fails, is
     tombstoned; then G1 arrives under K18b and gets its proof back by hash.*)
val g18a = goal_of ctxt "(z::nat) + 0 = z"
val g18b = goal_of ctxt "rev (rev (xs::nat list)) = xs"
val p18 = "(rule rev_rev_ident)[1]"
val h18b = Hasher.goal_at 1 (ctxt, g18b)
val _ = S.update_cached_proof thy {id = "K18a", hash = SOME h18b, rewrites = false} (t1, p18)
(*the search records another text under the preset id (the collision marks, under ML_debugger, would say so: test 20)*)
val (_, st18a) = run_auto {read = true, write = true} (SOME "K18a") ctxt g18a
val _ = assert (Thm.no_prems st18a andalso tombs_of "K18a" = 1) "test18 first call"
val (txt18, st18b) = run_auto {read = true, write = true} (SOME "K18b") ctxt g18b
val _ = assert (txt18 = p18 andalso Thm.no_prems st18b) "test18 verbatim"
val _ = assert (map #hash (puts_of "K18b") = [SOME h18b] andalso tombs_of "K18b" = 0) "test18 promoted"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*19: the skip rule must not fire on a DIFFERENT record.  Whether the search
     could also close G1 does not matter: the discriminator is the verbatim
     hand-written text, which no search can produce (a searched text begins
     with "Auto_Sledgehammer.pre_simproc_on_concl, ").*)
val g19 = goal_of ctxt "rev (rev (ys::nat list)) = ys"
val h19 = Hasher.goal_at 1 (ctxt, g19)
val p19 = "(rule rev_rev_ident)[1]"
val _ = S.update_cached_proof thy {id = "K19", hash = NONE, rewrites = false} (t1, "(fail)[1]")
val _ = S.update_cached_proof thy {id = "other19", hash = SOME h19, rewrites = false} (t1, p19)
(*the promotion rewrites K19 with another text (the collision marks, under ML_debugger, would say so: test 20)*)
val (txt19, st19) = run_auto {read = true, write = true} (SOME "K19") ctxt g19
val _ = assert (txt19 = p19 andalso Thm.no_prems st19) "test19 verbatim"
val _ = assert (tombs_of "K19" = 1 andalso map #hash (puts_of "K19") = [NONE, SOME h19]) "test19 frames"
val _ = S.force_reload thy
(*promotion is a copy: the stored budget travels with the text*)
val _ = assert (S.get_cached_proof thy "K19" = SOME (t1, p19)) "test19 reload"
\<close>

ML \<open>
val _ = S.invalidate_store thy
(*19b: all_auto replays under k = nprem: a two-subgoal state, a two-part text.
     The context is taken afresh: the state is built from a theorem of THIS
     theory stage, and the earlier context belongs to an earlier one.*)
val ctxt = \<^context>
val g19b = goal_of ctxt "(u::nat) + 0 = u & rev (rev (vs::nat list)) = vs"
          |> resolve_tac ctxt @{thms conjI} 1 |> Seq.hd
val _ = assert (Thm.nprems_of g19b = 2) "test19b two subgoals"
val h19b = Hasher.all_goals (ctxt, g19b)
val p19b = "((rule add_0_right)[1], (rule rev_rev_ident)[1])"
val _ = S.update_cached_proof thy {id = "other19b", hash = SOME h19b, rewrites = false} (t1, p19b)
val n19b = length (frames ())
val (fut19b, st19b) = Solver.all_auto (opts {read = true, write = false} (SOME "K19b")) ctxt g19b
val (_, txt19b) = Future.join fut19b
val _ = assert (txt19b = p19b) "test19b verbatim"
val _ = assert (Thm.no_prems st19b) "test19b closed"
val _ = assert (length (frames ()) = n19b) "test19b no frame"

(*19c: all_auto's hit by id, handed back as it stands*)
val _ = S.update_cached_proof thy {id = "K19c", hash = NONE, rewrites = false} (t1, p19b)
val n19c = length (frames ())
val (fut19c, st19c) = Solver.all_auto (opts {read = true, write = true} (SOME "K19c")) ctxt g19b
val _ = assert (snd (Future.join fut19c) = p19b) "test19c verbatim"
val _ = assert (Thm.no_prems st19c) "test19c closed"
val _ = assert (length (frames ()) = n19c) "test19c no frame"

(*19d: all_auto's hit by id at scale 3: the record's times on this machine's clock*)
val _ = S.update_cached_proof thy {id = "K19d", hash = NONE, rewrites = false} (tR, p19b)
val n19d = length (frames ())
val (t19d, txt19d, st19d) = at_scale "3.0" (fn () =>
  let val (fut, st) = Solver.all_auto (opts {read = true, write = true} (SOME "K19d")) ctxt g19b
   in (fst (Future.join fut), snd (Future.join fut), st) end)
val _ = assert (S.ms_of_times t19d = (12963, 26295) andalso txt19d = p19b andalso Thm.no_prems st19d)
               "test19d scale 3"
val _ = assert (S.get_cached_proof thy "K19d" = SOME (tR, p19b) andalso length (frames ()) = n19d)
               "test19d the record unchanged, no frame"
\<close>

section \<open>The MePo cache: P1-P4\<close>

text \<open>Without facts, \<open>fast_mepo\<close>'s search cannot prove \<open>mepo_c = 3\<close>: closed, it was replayed.\<close>

axiomatization mepo_c :: nat where mepo_c_ax: "mepo_c = 3"

ML \<open>
val ctxt = \<^context>
fun mepo ctxt st = Option.map fst (Seq.pull (Solver.fast_mepo_tac (Time.fromSeconds 5) ctxt 1 st))
fun closes ctxt st = Option.map Thm.no_prems (mepo ctxt st) = SOME true
val gP = goal_of ctxt "mepo_c = 3"
val hP = Hasher.goal_at 1 (ctxt, gP)
val pP = "(rule mepo_c_ax)"

val _ = S.invalidate_store thy
val _ = assert (is_none (mepo ctxt gP)) "P setup the search fails"

(*P1: a hit by id writes nothing*)
val _ = S.invalidate_store thy
val _ = S.update_cached_proof thy {id = Hasher.hex hP, hash = NONE, rewrites = false} (t1, pP)
val bytesP1 = File.read path
val _ = assert (closes ctxt gP andalso File.read path = bytesP1) "P1"

(*P2: a hit by hash, under another id, writes nothing*)
val _ = S.invalidate_store thy
val _ = S.update_cached_proof thy {id = "otherP2", hash = SOME hP, rewrites = false} (t1, pP)
val bytesP2 = File.read path
val _ = assert (closes ctxt gP andalso File.read path = bytesP2) "P2"

(*P3: a miss searches and writes its proof under the subgoal's hex and hash*)
val _ = S.invalidate_store thy
val gP3 = goal_of ctxt "(r::nat) + 0 = r"
val hP3 = Hasher.goal_at 1 (ctxt, gP3)
val _ = assert (closes ctxt gP3) "P3 closed"
val _ = assert (map #hash (puts_of (Hasher.hex hP3)) = [SOME hP3]) "P3 written"

(*P4: with the option off, nothing is read and nothing written*)
val ctxt_off = Config.put S.enable_proof_store false ctxt
val _ = S.invalidate_store thy
val _ = S.update_cached_proof thy {id = Hasher.hex hP, hash = SOME hP, rewrites = false} (t1, pP)
val bytesP4 = File.read path
val _ = assert (is_none (mepo ctxt_off gP)) "P4 not read"
val _ = assert (closes ctxt_off gP3 andalso File.read path = bytesP4) "P4 not written"
\<close>

section \<open>The method \<open>stored_proof\<close>: M1-M5\<close>

ML \<open>
val ctxt = \<^context>
(*true iff the method text closes the goal when evaluated as `by` evaluates it: Method.evaluate
  first runs every named method once on a state with no subgoals (Method.method_closure)*)
fun by_method ctxt text st =
  let val kws = Keyword.no_major_keywords (Thy_Header.get_keywords' ctxt)
      val m = #1 (Parse.read_embedded ctxt kws (Method.parser 0) (Input.string text))
   in case Seq.pull (Method.evaluate m ctxt [] (ctxt, st)) of
        SOME (Seq.Result (_, st'), _) => Thm.no_prems st'
      | _ => false
  end
val gM = goal_of ctxt "(m::nat) + 0 = m"
val hM = Hasher.all_goals (ctxt, gM)

val _ = S.invalidate_store thy
(*M1: by id, given as a name or as a string; nothing written*)
val _ = S.update_cached_proof thy {id = "KM1", hash = NONE, rewrites = false} (t1, "(simp)[1]")
val _ = S.update_cached_proof thy {id = "K M1", hash = NONE, rewrites = false} (t1, "(simp)[1]")
val bytesM1 = File.read path
val _ = assert (by_method ctxt "stored_proof KM1" gM andalso by_method ctxt "stored_proof \"K M1\"" gM
                andalso File.read path = bytesM1) "M1"

val _ = S.invalidate_store thy
(*M2: by hash, without an id and under an id that holds nothing; nothing written*)
val _ = S.update_cached_proof thy {id = "otherM2", hash = SOME hM, rewrites = false} (t1, "(simp)[1]")
val bytesM2 = File.read path
val _ = assert (by_method ctxt "stored_proof" gM andalso by_method ctxt "stored_proof KM2" gM
                andalso File.read path = bytesM2) "M2"

val _ = S.invalidate_store thy
(*M3: nothing stored: fails, and writes nothing*)
val _ = assert (not (by_method ctxt "stored_proof" gM) andalso not (File.exists path)) "M3"

val _ = S.invalidate_store thy
(*M4: a failing record fails and leaves the file untouched; one `by` replays it once, so the
      lookup ran once.  The yardstick is one replay's count, as in 17b*)
val _ = replays := 0
val _ = \<^try>\<open>ignore (Solver.eval_prf_str kws 1 (S.replay_limits t1) "count_fail" (ctxt, gM))
                 catch Solver.Auto_Fail _ => ()\<close>
val per_replay_M4 = ! replays
val _ = S.update_cached_proof thy {id = "KM4", hash = SOME hM, rewrites = false} (t1, "count_fail")
val bytesM4 = File.read path
val _ = replays := 0
val _ = assert (not (by_method ctxt "stored_proof KM4" gM)) "M4 fails"
val _ = assert (File.read path = bytesM4
                andalso S.get_cached_proof_by_hash thy hM = SOME (t1, "count_fail")) "M4 untouched"
val _ = assert (per_replay_M4 > 0 andalso ! replays = per_replay_M4)
               ("M4 one replay: " ^ string_of_int (! replays))
\<close>

declare [[enable_proof_store = false]]

ML \<open>
(*M5: in Isar, with the option off*)
val _ = S.invalidate_store thy
val _ = S.update_cached_proof thy {id = "KM5", hash = NONE, rewrites = false} (t1, "(simp)[1]")
\<close>

lemma stored_proof_M5: "(q::nat) + 0 = q" by (stored_proof KM5)

ML \<open>
(*the proof may have been forked: it ends before the store changes again*)
val _ = Thm.consolidate @{thms stored_proof_M5}
\<close>

declare [[enable_proof_store = true]]

section \<open>The collision marks: test 20\<close>

ML \<open>
(*warnings printed while f runs, in order; the hook is process-global, so this
  is for a single-threaded stretch of a test*)
fun capture_warnings f =
  let val got = Unsynchronized.ref ([] : string list)
   in Unsynchronized.setmp Private_Output.warning_fn (fn outs => got := implode outs :: ! got) f ();
      rev (! got)
  end
fun collision_warnings ws = filter (String.isPrefix "Proof store: ") ws
fun four_lines id (old_ms, old_head) (new_ms, new_head) =
  "Proof store: two different proofs were written under one proof id in this session.\n\
  \  id: " ^ id ^ "\n\
  \  first (" ^ string_of_int old_ms ^ " ms): " ^ old_head ^ "\n\
  \  now (" ^ string_of_int new_ms ^ " ms): " ^ new_head
(*the marks are a debugging aid: the store reads ML_debugger at each write, from
  the theory it is given, so the option is set on that value alone -- in both
  directions, since the process may have been started with it on*)
val thy_dbg = Config.put_global ML_Options.debugger true thy
val thy_off = Config.put_global ML_Options.debugger false thy
fun write thy id rewrites (t, text) = S.update_cached_proof thy {id = id, hash = NONE, rewrites = rewrites} (t, text)

(*close_store first: invalidate_store keeps this session's marks by design, and a
  second evaluation of this block would otherwise meet the first one's*)
val _ = S.close_store thy
val _ = S.invalidate_store thy
(*20: under ML_debugger, a second, different text under an id this session wrote
     warns, with exactly these four lines ...*)
val w20 = capture_warnings (fn () =>
  (S.update_cached_proof thy_dbg {id = "K20", hash = NONE, rewrites = false} (t1, "pA");
   S.update_cached_proof thy_dbg {id = "K20", hash = NONE, rewrites = false} (t1, "pB")))
val _ = assert (collision_warnings w20 = [four_lines "K20" (100, "pA") (100, "pB")])
               "test20 a differing write under a marked id warns, in four lines"

(*20b: ... unless the writer rewrites its own key by design: such writes neither
      warn nor mark, so a later rewrites = false write of yet another text under
      that id finds no mark and stays silent*)
val w20b = capture_warnings (fn () =>
  (write thy_dbg "K20b" true (t1, "pA"); write thy_dbg "K20b" true (t1, "pB");
   write thy_dbg "K20b" false (t1, "pC")))
val _ = assert (null (collision_warnings w20b)) "test20b rewrites = true neither warns nor marks"
val _ = assert (S.get_cached_proof thy "K20b" = SOME (t1, "pC")) "test20b the last write stands"

(*20c: without ML_debugger nothing is marked and nothing warns, whatever is written*)
val w20c = capture_warnings (fn () =>
  (write thy_off "K20c" false (t1, "pA"); write thy_off "K20c" false (t1, "pB");
   write thy_dbg "K20c" false (t1, "pC")))
val _ = assert (null (collision_warnings w20c)) "test20c no marks without ML_debugger"

(*20d: the same text again, at another time, is not a collision: the digest of the
      text is what is compared*)
val w20d = capture_warnings (fn () =>
  (write thy_dbg "K20d" false (t1, "pA"); write thy_dbg "K20d" false (t2, "pA")))
val _ = assert (null (collision_warnings w20d)) "test20d the same text at another time is silent"

(*20e: a rewriting write in between neither moves the mark nor clears it: the third
      write, a third text, is still measured against the FIRST one*)
val w20e = capture_warnings (fn () =>
  (write thy_dbg "K20e" false (t1, "pA"); write thy_dbg "K20e" true (t1, "pB");
   write thy_dbg "K20e" false (t1, "pC")))
val _ = assert (collision_warnings w20e = [four_lines "K20e" (100, "pA") (100, "pC")])
               "test20e a rewriting write neither moves nor clears the mark"

(*20f: the mark outlives its record through a tombstone -- why `written` is not
      derived from `proofs`*)
val w20f = capture_warnings (fn () =>
  (write thy_dbg "K20f" false (t1, "pA"); S.invalidate_proof_cache false "K20f" thy;
   write thy_dbg "K20f" false (t1, "pB")))
val _ = assert (collision_warnings w20f = [four_lines "K20f" (100, "pA") (100, "pB")])
               "test20f the mark outlives the tombstoned record"

(*20g: re-reading the file says nothing about what this session wrote*)
val w20g = capture_warnings (fn () =>
  (write thy_dbg "K20g" false (t1, "pA"); ignore (S.force_reload thy);
   write thy_dbg "K20g" false (t1, "pB")))
val _ = assert (not (null (collision_warnings w20g))) "test20g the mark survives a reload"

(*20h: two texts with one head -- the first 120 symbols, a newline among them
      rendered as a space -- still collide: the digest is compared, the head only
      shown, as one line*)
val long_a = "a,\n" ^ replicate_string 200 "b" ^ "A"
val long_b = "a,\n" ^ replicate_string 200 "b" ^ "B"
val head_ab = "a, " ^ replicate_string 117 "b" ^ " ..."
val w20h = capture_warnings (fn () =>
  (write thy_dbg "K20h" false (t1, long_a); write thy_dbg "K20h" false (t1, long_b)))
val _ = assert (collision_warnings w20h = [four_lines "K20h" (100, head_ab) (100, head_ab)])
               "test20h two texts with one head collide, and the head is one line"

(*20i, last, since it removes the file the frame assertions scan: dropping the data
      does not un-write what this session wrote*)
val w20i = capture_warnings (fn () =>
  (write thy_dbg "K20i" false (t1, "pA"); S.invalidate_store thy;
   write thy_dbg "K20i" false (t1, "pB")))
val _ = assert (not (null (collision_warnings w20i))) "test20i the mark survives invalidate_store"
\<close>

end
