theory Test_Proof_Store_Theory_End
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

text \<open>
  The proof store at a theory's end and when the theory is consolidated: only an
  evaluation that appended rewrites the store file, and only if the rewrite at least
  halves it; and a store written by path (W1-W2, T15: ai-artifacts/PROOF_REPLAY_PLAN.md
  section 5).  Each child theory lives in a temporary directory, removed when its block
  ends.  "As it was" means the same bytes and the same file id: a rewrite goes through
  a rename, so it changes the id even when the bytes come out equal.
\<close>

ML \<open>
structure F = Proof_Store_Format
structure S = Phi_Proof_Store

fun assert b msg = if b then () else error ("FAIL: " ^ msg)
fun fsize p = OS.FileSys.fileSize (File.platform_path p)
fun records p = rev (F.scan_file cons p [])
fun child_of parents dir name =
  Resources.begin_theory
    {name = {node = "", master_dir = dir, theory = name}, pos = Position.none, imports = [],
     options = [], keywords = [], condition_bad = (false, ""), errors = [], initiators = []}
    parents
fun child dir name = child_of [\<^theory>] dir name
fun no_temp_file dir = forall (fn n => not (String.isSubstring ".tmp." n)) (File.read_dir dir)

fun snapshot p = (Bytes.read p, OS.FileSys.fileId (File.platform_path p))
fun as_it_was p (bytes, id) =
  Bytes.eq (bytes, Bytes.read p) andalso
  OS.FileSys.compare (id, OS.FileSys.fileId (File.platform_path p)) = EQUAL

fun record c id n = {id = id, hash = NONE, cpu_ms = 1, wall_ms = 2, proof = replicate_string n c}
(*a frame appended straight to the file*)
fun put id n = F.encode_put (record "p" id n)
(*the evaluation's write, and a write of another text of the same length*)
fun write_text c thy id n =
  S.update_cached_proof thy {id = id, hash = NONE, rewrites = false}
    (S.times_of_ms (1, 2), replicate_string n c)
val write = write_text "q"
val write_again = write_text "r"
fun live id n = F.PUT (record "q" id n)

fun chmod mode path =
  assert (Isabelle_System.bash ("chmod " ^ mode ^ " " ^ File.bash_path path) = 0) ("chmod " ^ mode)
(*warnings printed while f runs, in order; the hook is process-global, so this
  is for a single-threaded stretch of a test*)
fun capture_warnings f =
  let val got = Unsynchronized.ref ([] : string list)
   in Unsynchronized.setmp Private_Output.warning_fn (fn outs => got := implode outs :: ! got) f ();
      rev (! got)
  end
(*polls every 50 ms, for up to 10 s*)
fun wait_until msg f =
  let fun loop n = if f () then () else if n = 0 then error ("FAIL: " ^ msg)
                   else (Time.sleep (Time.fromMilliseconds 50); loop (n - 1))
   in loop 200 end
\<close>

section \<open>The rule: T1\<close>

ML \<open>
val _ = assert (not (F.worth_compacting {file = 0, live = 0})) "T1 0/0"
val _ = assert (not (F.worth_compacting {file = 7, live = 7})) "T1 7/7"
val _ = assert (F.worth_compacting {file = 10, live = 0}) "T1 10/0"
val _ = assert (F.worth_compacting {file = 10, live = 5}) "T1 10/5"
val _ = assert (not (F.worth_compacting {file = 9, live = 5})) "T1 9/5"
\<close>

section \<open>Theory end: T2-T10\<close>

ML \<open>
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    (*T2: a reader leaves a three-quarters superseded file as it was*)
    val thy = child dir "R"
    val p = S.store_path thy
    val _ = List.app (fn _ => File.append p (put "k" 100)) (1 upto 4)
    val file0 = snapshot p
    val _ = assert (is_some (S.get_cached_proof thy "k")) "T2 read"
    val _ = Theory.end_theory thy
    val _ = assert (as_it_was p file0) "T2 a reader leaves the file as it was"

    (*T3: a store never used is left as it was*)
    val _ = Theory.end_theory (child dir "R")
    val _ = assert (as_it_was p file0) "T3 an unused store is left as it was"

    (*T5: appended, the rewrite would not halve the file: the old bytes, then the new frame*)
    val thy = child dir "A"
    val p = S.store_path thy
    val _ = File.append p (put "a" 100)
    val _ = File.append p (put "b" 100)
    val bytes0 = File.read p
    val _ = write thy "a" 50
    val _ = Theory.end_theory thy
    val _ = assert (File.read p = bytes0 ^ F.frame (F.encode_record (live "a" 50))) "T5 below the rule"

    (*T6: at 2L = F rewritten to the live frame; at 2L = F + 1 not*)
    val thy = child dir "B"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val _ = write thy "k" 100
    val _ = assert (fsize p = 2 * size (put "k" 100)) "T6 setup 2L = F"
    val _ = Theory.end_theory thy
    val _ = assert (records p = [live "k" 100] andalso fsize p = size (put "k" 100)) "T6 at 2L = F rewritten"
    val _ = assert (no_temp_file dir) "T6 no temp file"
    val thy = child dir "C"
    val p = S.store_path thy
    val _ = File.append p (put "k" 99)
    val _ = write thy "k" 100
    val _ = assert (2 * size (put "k" 100) = fsize p + 1) "T6 setup 2L = F + 1"
    val file1 = snapshot p
    val _ = Theory.end_theory thy
    val _ = assert (as_it_was p file1) "T6 at 2L = F + 1 not rewritten"

    (*T7: after a rewrite every live id is found and a tombstoned one is absent*)
    val thy = child dir "D"
    val p = S.store_path thy
    val _ = List.app (fn i => File.append p (put ("k" ^ string_of_int i) 100)) (1 upto 6)
    val _ = List.app (fn i => S.invalidate_proof_cache false ("k" ^ string_of_int i) thy) (1 upto 4)
    val _ = Theory.end_theory thy
    val _ = assert (length (records p) = 2) "T7 rewritten"
    val thy = child dir "D"
    val _ = assert (is_some (S.get_cached_proof thy "k5") andalso is_some (S.get_cached_proof thy "k6")
                    andalso is_none (S.get_cached_proof thy "k1")) "T7 after the rewrite"

    (*T8: a child appends and never ends; a second child finds the record*)
    val _ = write (child dir "N") "n" 10
    val _ = assert (is_some (S.get_cached_proof (child dir "N") "n")) "T8 an evaluation that never ends"

    (*T9: force_reload after an append: the end still applies the rule*)
    val thy = child dir "F"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val _ = write thy "k" 100
    val _ = S.force_reload thy
    val _ = Theory.end_theory thy
    val _ = assert (records p = [live "k" 100]) "T9 force_reload keeps the evaluation's append"

    (*T10: the begin wrapper clears the flag a child inherits from its ended parent*)
    val parent = Theory.end_theory (child dir "P")
    val thy = child_of [parent] dir "Q"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val _ = write thy "k" 100
    val _ = Theory.end_theory thy
    val _ = assert (records p = [live "k" 100]) "T10 the end of a child of an ended theory"

    (*T10: the flag lives in the theory value, so a re-run end does the work again*)
    val thy = child dir "E"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val _ = write thy "k" 100
    val _ = Theory.end_theory thy
    val _ = assert (records p = [live "k" 100]) "T10 the first end rewrites"
    val _ = write_again thy "k" 100
    val _ = assert (fsize p = 2 * size (put "k" 100)) "T10 setup 2L = F again"
    val _ = Theory.end_theory thy
    val _ = assert (records p = [F.PUT (record "r" "k" 100)]) "T10 a re-run end rewrites again"
  in () end)
\<close>

ML \<open>
(*T4: in a directory that is not writable, an end with the store unused and an end
  after a lookup print no warning*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    val thy = child dir "W"
    val _ = File.append (S.store_path thy) (put "k" 100)
    val _ = chmod "0555" dir
    val ws = capture_warnings (fn () => ignore (Theory.end_theory thy))
    val thy = child dir "W"
    val found = is_some (S.get_cached_proof thy "k")
    val ws' = capture_warnings (fn () => ignore (Theory.end_theory thy))
    val _ = chmod "0755" dir
    val _ = assert found "T4 read"
    val _ = assert (null ws andalso null ws') ("T4 no warning: " ^ commas (ws @ ws'))
  in () end)
\<close>

section \<open>Registered tasks: T11\<close>

ML \<open>
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    (*registering loads nothing*)
    val thy = child dir "T"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val _ = File.append p (put "dead" 100)
    val promise = Future.promise I : unit future
    val _ = S.register_async_task (Future.task_of promise) thy
    val _ = File.append p (put "late" 5)
    val _ = assert (is_some (S.get_cached_proof thy "late")) "T11 registering loads nothing"

    (*the end waits for the task, though a tombstone came in between*)
    val _ = S.invalidate_proof_cache false "dead" thy
    val _ = write thy "k" 100
    val size1 = fsize p
    val _ = Theory.end_theory thy
    val _ = File.append p (put "later" 5)
    val _ = Time.sleep (Time.fromMilliseconds 300)
    val waited = is_none (S.get_cached_proof thy "later") andalso fsize p > size1

    (*then the deferred work compacts under the rule and drops the entry*)
    val _ = Future.fulfill promise ()
    val _ = assert waited "T11 the end waits for the registered task"
    val _ = wait_until "T11 compacted after the task" (fn () => fsize p < size1)
    val _ = assert (length (records p) = 3) "T11 the three live frames"
    (*the entry, loaded before "later" came in, misses it until the deferred work drops it*)
    val _ = wait_until "T11 the deferred work drops the entry"
              (fn () => is_some (S.get_cached_proof thy "later"))
    val _ = assert (is_none (S.get_cached_proof thy "dead")) "T11 the records"

    (*a re-run end, as PIDE makes after an edit, after the first end's deferred work
      was cancelled: the tasks are still registered*)
    val thy = child dir "C"
    val p = S.store_path thy
    val _ = List.app (fn _ => File.append p (put "k" 100)) (1 upto 3)
    val promise = Future.promise I : unit future
    val _ = S.register_async_task (Future.task_of promise) thy
    val _ = write thy "k" 100
    val g = Future.new_group NONE
    val _ = Future.task_context "end" g Theory.end_theory thy
    val _ = Future.cancel_group g
    val _ = File.append p (put "x" 5)
    val size1 = fsize p
    val _ = Theory.end_theory thy
    val _ = Time.sleep (Time.fromMilliseconds 500)
    val waited = fsize p = size1
    val _ = Future.fulfill promise ()
    val _ = assert waited "T11 the re-run end waits for the task"
    val _ = wait_until "T11 the re-run end compacted after the task" (fn () => fsize p < size1)

    (*the deferred work forgets the tasks it waited for*)
    val thy = child dir "G"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val promise = Future.promise I : unit future
    val _ = S.register_async_task (Future.task_of promise) thy
    val _ = write thy "k" 100
    val g = Future.new_group NONE
    val _ = Future.task_context "end" g Theory.end_theory thy
    val _ = Future.fulfill promise ()
    val _ = wait_until "T11 the deferred work finished" (fn () => null (Future.snapshot [g]))
    val _ = assert (fsize p = size (put "k" 100)) "T11 setup compacted after the task"
    val _ = write_again thy "k" 100
    val _ = assert (fsize p = 2 * size (put "k" 100)) "T11 setup 2L = F again"
    val _ = Theory.end_theory thy
    val _ = assert (fsize p = size (put "k" 100)) "T11 the next end compacts at once"

    (*the begin wrapper drops the theory's tasks*)
    val thy = child dir "H"
    val p = S.store_path thy
    val promise = Future.promise I : unit future
    val _ = S.register_async_task (Future.task_of promise) thy
    val thy = child dir "H"
    val _ = File.append p (put "k" 100)
    val _ = write thy "k" 100
    val _ = Theory.end_theory thy
    val compacted = fsize p = size (put "k" 100)
    val _ = Future.fulfill promise ()
    val _ = assert compacted "T11 begun again, the end compacts at once"
  in () end)
\<close>

section \<open>The file decides: T12\<close>

ML \<open>
(*the table in memory only gates: the file read again decides.  A load that failed
  leaves the table empty, so the rule holds in memory; on the file it does not*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    val thy = child dir "U"
    val p = S.store_path thy
    val _ = File.append p (put "z" 100)
    val _ = chmod "0200" p
    val _ = assert (is_none (S.get_cached_proof thy "z")) "T12 the load failed"
    val _ = chmod "0600" p
    val _ = write thy "a" 10
    val _ = assert (File.read p = put "z" 100 ^ F.frame (F.encode_record (live "a" 10))) "T12 setup"
    val file0 = snapshot p
    val _ = Theory.end_theory thy
    val _ = assert (as_it_was p file0) "T12 the file decides"
  in () end)
\<close>

section \<open>Legacy migration: T13\<close>

ML \<open>
(*a reader with a loaded table does not migrate, and a writer still does*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    val thy = child dir "M"
    val p = S.store_path thy
    val legacy = Path.ext "proof-cache" (Path.append dir (Path.basic "M"))
    val _ = File.append legacy (put "old" 10)
    val _ = chmod "0555" dir
    val found = Unsynchronized.ref false
    val ws = capture_warnings (fn () => found := is_some (S.get_cached_proof thy "old"))
    val created = File.exists p
    val _ = chmod "0755" dir
    val _ = assert (! found andalso length ws = 1 andalso not created) "T13 read, not migrated"
    val _ = assert (is_some (S.get_cached_proof thy "old") andalso not (File.exists p))
              "T13 a second lookup creates no file"
    val _ = write thy "new" 10
    val _ = assert (records p = [F.PUT (record "p" "old" 10), live "new" 10]) "T13 a write migrates"
  in () end)
\<close>

section \<open>After the end: T14\<close>

ML \<open>
(*What Isabelle does when a theory is consolidated (build.ML:151, document.ML:813).
  Its own hooks export the theory's parents, and a second export under one theory
  name fails the session: consolidate each child once.*)
fun consolidate thy =
  Thy_Presentation.apply_hooks
    {options = Options.put_string "document" "false" (Options.default []),
     file_pos = Position.none, adjust_pos = I, segments = []} thy

(*each child is ended untouched, then its store is used on the value before the end,
  as from a proof that Isabelle forks, then the ended value is consolidated*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    (*an append at 2L = F: rewritten, and the entry dropped*)
    val thy = child dir "LA"
    val p = S.store_path thy
    val _ = File.append p (put "k" 100)
    val ended = Theory.end_theory thy
    val _ = write thy "k" 100
    val _ = assert (fsize p = 2 * size (put "k" 100)) "T14 setup 2L = F"
    val _ = consolidate ended
    val _ = assert (records p = [live "k" 100] andalso fsize p = size (put "k" 100)) "T14 rewritten"
    val _ = assert (no_temp_file dir) "T14 no temp file"
    val _ = File.append p (put "x" 5)
    val _ = assert (is_some (S.get_cached_proof thy "x")) "T14 the entry of an append was dropped"

    (*an append below the rule: the old bytes, then the new frame*)
    val thy = child dir "LB"
    val p = S.store_path thy
    val _ = File.append p (put "a" 100)
    val _ = File.append p (put "b" 100)
    val bytes0 = File.read p
    val ended = Theory.end_theory thy
    val _ = write thy "a" 50
    val _ = consolidate ended
    val _ = assert (File.read p = bytes0 ^ F.frame (F.encode_record (live "a" 50))) "T14 below the rule"

    (*a lookup: the file as it was, and the entry dropped*)
    val thy = child dir "LC"
    val p = S.store_path thy
    val _ = List.app (fn _ => File.append p (put "k" 100)) (1 upto 4)
    val file0 = snapshot p
    val ended = Theory.end_theory thy
    val _ = assert (is_some (S.get_cached_proof thy "k")) "T14 read"
    val _ = consolidate ended
    val _ = assert (as_it_was p file0) "T14 a reader leaves the file as it was"
    val _ = File.append p (put "x" 5)
    val _ = assert (is_some (S.get_cached_proof thy "x")) "T14 the entry of a lookup was dropped"
  in () end)
\<close>

section \<open>Writing a store by path: W1-W2\<close>

ML \<open>
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    (*W1: frames written to a fresh path are read back by the store of a theory there*)
    val p = S.store_file dir "W"
    val h = Hasher.string "goal W"
    val _ = S.append_store_file p ("k1", {hash = SOME h, time = S.times_of_ms (1, 2), proof = "p1"})
    val _ = S.append_store_file p ("k2", {hash = NONE, time = S.times_of_ms (3, 4), proof = "p2"})
    val thy = child dir "W"
    val _ = assert (File.eq (S.store_path thy, p)) "W1 the theory's store"
    val _ = assert (S.get_cached_proof thy "k1" = SOME (S.times_of_ms (1, 2), "p1")
                    andalso S.get_cached_proof thy "k2" = SOME (S.times_of_ms (3, 4), "p2")
                    andalso S.get_cached_proof_by_hash thy h = SOME (S.times_of_ms (1, 2), "p1"))
              "W1 read back"

    (*W2: a write to a path whose directory does not exist raises*)
    val absent = S.store_file (Path.append dir (Path.basic "absent")) "W"
    val _ = assert (not (can (S.append_store_file absent) ("k", {hash = NONE, time = S.times_of_ms (1, 2),
                                                               proof = "p"})))
              "W2 raises"
  in () end)
\<close>

section \<open>After \<open>stored_proof\<close>: T15\<close>

ML \<open>
(*a theory that only runs stored_proof leaves the store as append_store_file wrote it, though a
  rewrite would halve it*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    val p = S.store_file dir "SP"
    val _ = List.app (fn _ =>
              S.append_store_file p ("k", {hash = NONE, time = S.times_of_ms (1, 2), proof = "(simp)[1]"}))
            (1 upto 4)
    val file0 = snapshot p
    val thy = child dir "SP"
    val ctxt = Proof_Context.init_global thy
    val kws = Keyword.no_major_keywords (Thy_Header.get_keywords thy)
    val goal = Goal.init (Thm.cterm_of ctxt \<^prop>\<open>(x::nat) + 0 = x\<close>)
    val (_, (_, st)) =
      Phi_Sledgehammer_Solver.eval_prf_str kws 1
        {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 60)} "stored_proof k" (ctxt, goal)
    val _ = assert (Thm.no_prems st) "T15 replayed"
    val _ = Theory.end_theory thy
    val _ = assert (as_it_was p file0) "T15 the file as it was written"
  in () end)
\<close>

end
