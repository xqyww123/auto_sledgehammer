(* Building the Proof Store *)

(* ===========================================================================
   Proof store on-disk format: a crash-robust append log.

   The file is a sequence of self-delimited frames:

     [ magic : u32 BE = 0x6ABCDEF6 ][ len : u32 BE ][ crc32 : u32 BE ][ payload : len bytes ]

   crc32 is the standard IEEE 802.3 CRC-32 over (be32 len ++ payload).
   payload is a MessagePack-encoded record, tagged by its first element:

     PUT {id, hash, cpu_ms, wall_ms, proof}
                       <->  (4, (id, hash | nil, (cpu_ms, wall_ms), proof))
     TOMB id           <->  (2, id)
     (3, (id, hash | nil, ms, proof))  --  the single-time PUT, and
     (1, (id, ms, proof))              --  the pre-hash PUT.  Both decoded
                                           forever, never written:
                                           proofstore-merge.sh splices frames
                                           from old branches in.

   hash is the goal digest (Hasher.digest, a 64-bit word) or nil for a record
   that was stored without one.  cpu_ms is the calling thread's CPU time of
   the proof's replay and wall_ms its wall-clock time, both standard-machine
   ms; a legacy frame's single ms fills both.  Decoding is what migrates: a
   tag-1 frame and a tag-3 frame with a nil hash decode to the same record.

   Reading goes frame by frame from a stream: it scans for the magic,
   validates the crc and that len fits, and folds a step over the records in
   file order; the store's step is its `replay`.  A file's size is not
   bounded; one frame's is, by String.maxSize.
   A torn/half-written trailing frame, or a magic byte-sequence that happens
   to occur inside a payload, fails the crc check and the scanner resynchronises
   at the next magic occurrence -- so a crash never corrupts earlier records and
   never causes a wrong record to be accepted (beyond the 2^-32 crc collision).

   Writers are serialised within one process only.  Two processes writing one
   store file is not supposed to happen and is not coordinated: if it does,
   frames that interleave fail their crc and are skipped, and a compaction may
   drop the other process's records -- a lost record costs one re-search.

   MessagePack comes from the Performant_Isabelle_ML base session (mlmsgpack).
   This structure is deliberately exposed (no signature ascription) so the
   format can be unit-tested directly.
   =========================================================================== *)
structure Proof_Store_Format = struct

val magic_word = 0wx6ABCDEF6 : Word32.word

(* big-endian u32 as a 4-byte string *)
fun be32 (w : Word32.word) : string =
  let fun byte k = Char.chr (Word32.toInt (Word32.andb (Word32.>> (w, Word.fromInt (8 * k)), 0wxFF)))
   in String.implode [byte 3, byte 2, byte 1, byte 0] end

(* read big-endian u32 from string s at offset i *)
fun rd_be32 (s, i) =
  let fun b k = Word32.fromInt (Char.ord (String.sub (s, i + k)))
   in Word32.orb (Word32.<< (b 0, 0w24),
       Word32.orb (Word32.<< (b 1, 0w16),
        Word32.orb (Word32.<< (b 2, 0w8), b 3))) end

val MAGIC = be32 magic_word
val magic0 = String.sub (MAGIC, 0)

(* The register is kept as its low byte and the 24 bits above it, in tagged
   words: where Word.wordSize = 31 a Word32 is boxed, and would allocate at
   every byte. *)
local
  val table : Word32.word Vector.vector =
    Vector.tabulate (256, fn n =>
      let fun loop (c, 0) = c
            | loop (c, k) =
                loop (if Word32.andb (c, 0w1) = 0w1
                      then Word32.xorb (0wxEDB88320, Word32.>> (c, 0w1))
                      else Word32.>> (c, 0w1), k - 1)
       in loop (Word32.fromInt n, 8) end)
  val word = Word.fromLargeWord o Word32.toLargeWord
  val word32 = Word32.fromLargeWord o Word.toLargeWord
  val table_top = Vector.map (fn c => word (Word32.>> (c, 0w8))) table
  val table_low = Vector.map (fn c => word (Word32.andb (c, 0wxFF))) table
  fun update s (top, low) =
    let
      val n = size s
      fun loop i top low =
        if i = n then (top, low)
        else
          let val x = Word.toInt (Word.xorb (low, Word.fromInt (Char.ord (String.sub (s, i)))))
           in loop (i + 1) (Word.xorb (Word.>> (top, 0w8), Vector.sub (table_top, x)))
                           (Word.xorb (Word.andb (top, 0wxFF), Vector.sub (table_low, x)))
          end
    in loop 0 top low end
in
(* the crc of the strings' concatenation *)
fun crc32 (ss : string list) : Word32.word =
  let val (top, low) = fold update ss (0wxFFFFFF, 0wxFF)
   in Word32.xorb (Word32.orb (Word32.<< (word32 top, 0w8), word32 low), 0wxFFFFFFFF) end
end

datatype record =
    PUT of {id: string, hash: Hasher.digest option, cpu_ms: int, wall_ms: int, proof: string}
  | TOMB of string

local
  structure P = MessagePackBytesIO.Pack
  structure U = MessagePackBytesIO.Unpack
  val put_packer =
    P.packPair (P.packInt, P.packTuple4 (P.packString, P.packOption P.packWord64,
                                         P.packPair (P.packInt, P.packInt), P.packString))
  val tomb_packer = P.packPair (P.packInt, P.packString)
  fun put (id, hash, (cpu_ms, wall_ms), proof) =
    PUT {id = id, hash = hash, cpu_ms = cpu_ms, wall_ms = wall_ms, proof = proof}
  val rec_unpacker =
    U.unpackPair_dep' U.unpackInt (fn tag =>
      if tag = 4 then U.>> (U.unpackTuple4 (U.unpackString, U.unpackOption U.unpackWord64,
                                            U.unpackPair (U.unpackInt, U.unpackInt), U.unpackString), put)
      else if tag = 3 then U.>> (U.unpackTuple4 (U.unpackString, U.unpackOption U.unpackWord64,
                                                 U.unpackInt, U.unpackString),
                                 fn (id, hash, ms, proof) => put (id, hash, (ms, ms), proof))
      else if tag = 2 then U.>> (U.unpackString, TOMB)
      else if tag = 1 then U.>> (U.unpackTuple3 (U.unpackString, U.unpackInt, U.unpackString),
                                 fn (id, ms, proof) => put (id, NONE, (ms, ms), proof))
      else raise U.Unpack)
in
fun encode_record r =
  let val outs = BytesIO.mkOutstream ()
   in (case r of PUT {id, hash, cpu_ms, wall_ms, proof} =>
                   put_packer (4, (id, hash, (cpu_ms, wall_ms), proof)) outs
               | TOMB id => tomb_packer (2, id) outs);
      BytesIO.toString outs
  end
fun decode_record payload = #1 (U.doUnpack rec_unpacker (BytesIO.fromString payload))
end

fun frame payload =
  let val len_bytes = be32 (Word32.fromInt (size payload))
   in MAGIC ^ len_bytes ^ be32 (crc32 [len_bytes, payload]) ^ payload end

fun frame_size payload = 12 + size payload

fun encode_put r = frame (encode_record (PUT r))
fun encode_tombstone id = frame (encode_record (TOMB id))

fun is_new_format raw = size raw >= 4 andalso String.substring (raw, 0, 4) = MAGIC

(* Scanning reads ahead on the functional stream, where an earlier position
   stays readable: resynchronising is reading on from one byte after it. *)
local
  structure Stream = BinIO.StreamIO
  fun take n s = apfst Byte.bytesToString (Stream.inputN (s, n))

  (* the stream at the first magic from s on; NONE if none *)
  fun find_magic s =
    case Stream.input1 s of
      NONE => NONE
    | SOME (b, s') =>
        if Byte.byteToChar b = magic0 andalso #1 (take 4 s) = MAGIC then SOME s
        else find_magic s'
in

(* fold over the records of a stream, in file order; a stream that does not
   begin with the magic has none *)
fun scan f stream a =
  let
    fun loop s a =
     (BinIO.setInstream (stream, s);                              (* the chunks before s are let go *)
      case find_magic s of
        NONE => a
      | SOME m =>
          let val (hdr, body) = take 12 m
              fun resync () = loop (#2 (take 1 m)) a
           in if size hdr < 12 then a                              (* truncated header at EOF *)
              else
                let val len_bytes = String.substring (hdr, 4, 4)
                    val len = Word32.toInt (rd_be32 (hdr, 4))
                    val crc = rd_be32 (hdr, 8)
                 in if len > String.maxSize - 4 then resync ()     (* no string holds it: false/foreign *)
                    else
                      let val (payload, rest) = take len body
                       in if size payload < len then resync ()     (* len overruns: false/torn *)
                          else if crc32 [len_bytes, payload] <> crc
                          then resync ()                           (* crc mismatch: false/torn *)
                          else (case try decode_record payload of
                                  SOME r => loop rest (f r a)
                                | NONE => loop rest a)             (* framed but undecodable: skip *)
                      end
                end
          end)
    val s0 = BinIO.getInstream stream
   in if is_new_format (#1 (take 4 s0)) then loop s0 a else a end

end

fun scan_file f path a = File_Stream.open_input (fn stream => scan f stream a) path

(* whether rewriting a file of `file` bytes as its `live` bytes at least halves it *)
fun worth_compacting {file, live} = live < file andalso 2 * live <= file

end


signature PHI_PROOF_STORE = sig

type proof_id = string

(*The two times of a record: the calling thread's CPU time of the proof's
  replay and its wall-clock time.  Each replay limit derives from its own kind
  (replay_limits below), so a proof that waits on an external solver (its CPU
  stands still while the wall runs) is budgeted by what it actually costs.
  The field names are those of Thread_CPU.timing and of replay_limits.
  Every wire carries the pair as (cpu_ms, wall_ms) nested in ONE slot, and
  only times_of_ms / ms_of_times spell that order out.*)
type times = {thread_cpu: Time.time, wall: Time.time}
val zero_times : times
val add_times : times -> times -> times
val map_times : (Time.time -> Time.time) -> times -> times
val times_of_ms : int * int -> times
val ms_of_times : times -> int * int
val string_of_times : times -> string

type proof_cache = times * string

(*A record has two keys: its proof id, under which it is stored, and
  optionally the digest of the goal it proved.  `proofs` is the file's live
  set, keyed by id.  `by_hash` is the second index: goal digest -> (times, text)
  of the most recent write carrying that digest that was not short-circuited
  by update_cached_proof.  Which record that is when several ids share a
  digest is deliberately unspecified; every by-hash hit is replay-verified
  before use.  It lives in memory only, is rebuilt from the file's frames on
  load (tombstoned records included), and is insert-only except for
  invalidate_proof_cache_by_hash.  See ai-artifacts/PROOF_STORE_DOUBLE_KEY_PLAN.md.*)
type proof_record = {hash: Hasher.digest option, time: times, proof: string}
type store = {proofs: proof_record Symtab.table,
              by_hash: proof_cache Hasher.Tab.table}

(*Where this theory's store file lives.  Exported because user-facing messages
  name that path, and the naming convention must have exactly one source:
  store_file, the store of a theory of this short name in this directory.*)
val store_path : theory -> Path.T
val store_file : Path.T -> string -> Path.T
(*One PUT frame appended, the file made if absent; a failure raises.  For a writer
  outside any theory (TAT's compile): no mutex, no writability probe, no format
  check, and no theory's entry opened, so no theory end compacts for it.*)
val append_store_file : Path.T -> proof_id * proof_record -> unit

val get_store : theory -> store
val force_reload : theory -> store
(*The theory's end waits for the task before its store work; no file is touched.*)
val register_async_task : Task_Queue.task -> theory -> unit

val compact_and_store : theory -> unit
val close_store : theory -> unit
val invalidate_store : theory -> unit
(* val check_cache : string (*Document_ID*) -> Proof.context -> unit *)
val report_cache_is_outdated : bool (*whether warn*) -> theory -> unit

(*Each key fails on its own: under a lookup that maintains the store
  (store_access below), a record that does not replay under its id is
  tombstoned (invalidate_proof_cache: the id is gone, the digest entry stays --
  the text is still a proof of that goal), a by_hash entry that does not replay
  is forgotten in memory only (invalidate_proof_cache_by_hash: no frame, the
  file is untouched).*)
val get_cached_proof : theory -> proof_id -> proof_cache option
val get_cached_proof_by_hash : theory -> Hasher.digest -> proof_cache option
(*rewrites = true: the writer rewrites its own key by design (a guard-cache
  entry, whose verdict and delta change as decisions are made); a differing
  earlier text under that id is then an update, not a collision, and the write
  leaves no collision mark.  Marks are computed only under ML_debugger (see
  `written` below).*)
val update_cached_proof : theory -> {id: proof_id, hash: Hasher.digest option, rewrites: bool} -> proof_cache -> unit
val invalidate_proof_cache : bool (*whether warn*) -> proof_id -> theory -> unit
val invalidate_proof_cache_by_hash : Hasher.digest -> theory -> unit

type proof = string

(*Limits for replaying a recorded proof, each from the recorded time of its
  own kind.  The thread CPU limit is 1.5 x the recorded CPU time plus a slack
  for a machine busier now than then; the wall limit is 2 x the recorded wall
  time plus 3 s, the only one that can fire on a replay whose CPU stands still
  (an external solver, a loaded machine).  Overrunning either fails the
  replay; what a lookup then writes is its store_access (below).  Both are
  NOMINAL times: Thread_CPU.apply multiplies this machine's timeout_scale in
  itself -- so never multiply the factor in here.  replay_limits_with takes
  the slack; replay_limits is the store's own (1 s).*)
type replay_limits = {thread_cpu: Time.time, wall: Time.time option}
val replay_limits_with : Time.time (*slack*) -> times -> replay_limits
val replay_limits : times -> replay_limits

(*The write-side counterpart: divide a measurement by this machine's
  timeout_scale, so what lands in the store is standard-machine time and a slow
  machine does not hand every other machine an inflated replay budget.  Every
  write point must pass its measurement through this before storing it.
  machine_time is its inverse: a stored record's times on this machine's clock,
  as auto and all_auto hand them back on a hit.*)
val standard_time : times -> times
val machine_time : times -> times

(*What a record point measures: the calling thread's CPU time and the
  wall-clock elapsed; without a CPU clock the wall elapsed stands in for both.
  Only this thread's CPU is counted, so f must do its work here: a record
  point that forks records far less CPU than the replay will cost.*)
val timing : ('a -> 'b) -> 'a -> times * 'b

(*What a lookup may write.  Maintain tombstones an id, and forgets a hash entry,
  whose record failed to replay; Maintain_And_Promote also writes a record that
  replayed by hash under the id.  Only Read_Only writes nothing, so only it keeps
  a build on a loaded machine, where a sound proof may overrun its limits, from
  deleting what the compile wrote.*)
datatype store_access = Read_Only | Maintain | Maintain_And_Promote

(*The one lookup: the record under the id, then the hash index's record when a
  hash is given -- unless it is the record that just failed by id, which counts as
  failed without a replay.  Each replay runs under handle Timeout.TIMEOUT => NONE
  and derives its own limits from the record's times.  Answers the record that
  replayed with its result, and the records that failed, each once, in the order
  tried.  It reads the store whatever enable_proof_store says: each caller keeps
  its own gate.  ai-artifacts/PROOF_REPLAY_PLAN.md section 2.1.*)
val lookup_cached_proof :
      {id: proof_id, hash: Hasher.digest option, access: store_access}
   -> (context_state -> times * proof -> context_state option) (*the replay*)
   -> context_state
   -> ((times * proof) * context_state) option * (times * proof) list

val enable_proof_store : bool Config.T

end


structure Phi_Proof_Store : PHI_PROOF_STORE = struct

val enable_proof_store = Attrib.setup_config_bool \<^binding>\<open>enable_proof_store\<close> (K true)

type proof_id = string

type times = {thread_cpu: Time.time, wall: Time.time}
val zero_times = {thread_cpu = Time.zeroTime, wall = Time.zeroTime} : times
fun map_times f ({thread_cpu, wall} : times) = {thread_cpu = f thread_cpu, wall = f wall} : times
fun add_times (a : times) (b : times) =
  {thread_cpu = #thread_cpu a + #thread_cpu b, wall = #wall a + #wall b} : times
fun times_of_ms (cpu_ms, wall_ms) =
  {thread_cpu = Time.fromMilliseconds cpu_ms, wall = Time.fromMilliseconds wall_ms} : times
fun ms_of_times ({thread_cpu, wall} : times) = (Time.toMilliseconds thread_cpu, Time.toMilliseconds wall)
fun string_of_times ({thread_cpu, wall} : times) =
  "thread_cpu=" ^ Time.toString thread_cpu ^ " wall=" ^ Time.toString wall

type proof_cache = times * string
type proof_record = {hash: Hasher.digest option, time: times, proof: string}
type store = {proofs: proof_record Symtab.table,
              by_hash: proof_cache Hasher.Tab.table}

val empty_store = {proofs = Symtab.empty, by_hash = Hasher.Tab.empty} : store

open Proof_Store_Format  (*MAGIC, crc32, frame, scan, encode_put, encode_tombstone, ...*)

(*The only writers of `proofs` and `by_hash`.  A write overwrites the digest
  entry but never deletes the superseded one (that text still proves its own
  goal); a tombstone leaves `by_hash` alone.  Deleting there on a tombstone
  cascades: when an obligation is inserted ahead of n others, every one of
  them fails under its shifted id and would delete the very entry its
  successor is about to look up.  Hence the single deletion is
  store_forget_hash, reached only when a by_hash hit itself failed to replay.*)
fun store_update_proof (id, r : proof_record) ({proofs, by_hash}:store)
      = {proofs = Symtab.update (id, r) proofs,
         by_hash = (case #hash r of
                      SOME h => Hasher.Tab.update (h, (#time r, #proof r)) by_hash
                    | NONE => by_hash)} : store

fun store_invalidate_proof id ({proofs, by_hash}:store)
      = {proofs = Symtab.delete_safe id proofs, by_hash = by_hash} : store

fun store_forget_hash h ({proofs, by_hash}:store)
      = {proofs = proofs, by_hash = Hasher.Tab.delete_safe h by_hash} : store

(*The step of folding a file's records, in file order, into a store: last
  write wins, TOMB deletes the id.  Total by construction -- a raise here would
  make every load read as empty and every compaction fail.*)
fun replay (PUT {id, hash, cpu_ms, wall_ms, proof}) =
      store_update_proof (id, {hash = hash, time = times_of_ms (cpu_ms, wall_ms), proof = proof})
  | replay (TOMB id) = store_invalidate_proof id

(*The one conversion from a live record back to a payload.*)
fun put_payload id ({hash, time, proof} : proof_record) =
  let val (cpu_ms, wall_ms) = ms_of_times time
   in encode_record (PUT {id = id, hash = hash, cpu_ms = cpu_ms, wall_ms = wall_ms, proof = proof}) end

val put_frame = frame oo put_payload

(*the bytes of the file that a rewrite of these records leaves*)
fun live_bytes proofs = Symtab.fold (fn (id, r) => Integer.add (frame_size (put_payload id r))) proofs 0

(*0 if there is no such file*)
fun file_bytes path = \<^try>\<open>OS.FileSys.fileSize (File.platform_path path) catch _ => 0\<close>

(*The rule of theory end: a rewrite must at least halve the file.*)
fun halves path proofs = worth_compacting {file = file_bytes path, live = live_bytes proofs}

fun store_file dir name = Path.ext "proof-store" (Path.append dir (Path.basic name))

fun store_path thy =
      store_file (Resources.master_directory thy) (Context.theory_name {long=false} thy)

fun append_store_file path (id, r) = File.append path (put_frame id r)

(* The pre-rename file name.  Only ever READ, and only by migrate_legacy on the
   first touch of a theory's store; nothing appends to it again. *)
fun legacy_cache_path thy = Path.ext "proof-cache" (Path.drop_ext (store_path thy))

(* Whether the cache location admits the writes this module performs: creating
   the compaction temp file, appending to the data file, unlinking it. Probed
   with access(2) -- Isabelle's File structure has no writability predicate
   (Pure/General/file.ML), File.exists answers existence only.

   access(2) answers false for a path that does not exist, so the DIRECTORY is
   the thing to probe for the create case; the data file is probed only when it
   is already there. A read-only data file matters even under a writable
   directory: File.append would fail while File.rm would SUCCEED (unlink needs
   only directory permission) -- and silently deleting a deliberately read-only
   cache is worse than not writing at all. *)
fun accessible path modes =
  \<^try>\<open>OS.FileSys.access (File.platform_path path, modes) catch _ => false\<close>

fun probe_writable thy =
  let val dir = Resources.master_directory thy
      val data = store_path thy
   in File.is_dir dir andalso
      accessible dir [OS.FileSys.A_WRITE, OS.FileSys.A_EXEC] andalso
      (not (File.exists data) orelse accessible data [OS.FileSys.A_WRITE])
  end

(* Read the store from a new-format file. A file that does not begin with the
   magic is treated as empty -- there is NO backward compatibility with the
   pre-frame format; old caches are discarded. Best-effort: `read_file_state`
   answers empty for an unreadable file -- a cache primed by another user
   under a tight umask would otherwise raise EACCES from the read straight
   into the user's proof (the read happens before any write, so the
   writability probe cannot help).

   TWO readers, deliberately, because there are two callers with OPPOSITE needs.

   `read_file_state_exn` lets an I/O failure escape, at any point of the scan,
   and is what compaction must use: `compact_store` feeds this result straight
   back to `write_state_new`, so a reader that degrades to `empty_store` there
   does not degrade -- it TRUNCATES the user's cache to nothing and renames the
   empty payload over it.  Letting the exception out instead aborts the rewrite
   with the file byte-intact, and try_write answers the fallback.  Triggers are
   not only permissions: EIO, an NFS ESTALE, or EMFILE under a parallel build
   all raise here from an ordinary mode-0644 file.

   `read_file_state` degrades, and is what the pure read path uses.

   Nothing in `read_file_state_exn` catches: the scanner skips what is torn,
   corrupt or undecodable by itself, and with the read inside the scan a catch,
   in or around it, would turn an I/O failure mid-compaction into a rewrite
   from an empty or half-read table.  `replay` is total, so a raise from it is a bug and must abort
   compaction too.  An interrupt passes through the scanner. *)
fun read_file_state_exn path =
  if File.is_file path then scan_file replay path empty_store else empty_store

fun read_file_state path =
  \<^try>\<open>read_file_state_exn path catch _ => empty_store\<close>

(* Atomically write the live records as a fresh new-format file (tmp + rename).
   The temp file name carries the pid so two processes compacting the same
   theory never write the same temp path; it is read per call, since a
   top-level value would be the pid of the process that built the heap.
   File.write_list neither unlinks nor truncates back on failure, so a failed
   rename (or a mid-write ENOSPC) would orphan the temp file; unlink it and
   rethrow, leaving the verdict to the caller's guard. *)
fun write_state_new path (proofs : proof_record Symtab.table) =
  let val frames = Symtab.fold (fn (id, r) => cons (put_frame id r)) proofs []
      val tmp = Path.ext ("tmp." ^ string_of_int (PolyML.ml_pid ())) path
   in \<^try>\<open>
        (File.write_list tmp frames;
         OS.FileSys.rename {old = File.platform_path tmp, new = File.platform_path path})
        catch exn => (\<^try>\<open>File.rm tmp\<close>; Exn.reraise exn)\<close>
  end

(* Read up to n leading bytes of a file (cheap header probe). *)
fun read_header path n =
  if File.is_file path then File_Stream.open_input (File_Stream.input_size n) path else ""

(* Per-CACHE-FILE append lock: the in-process append mutex (so sibling threads of
   THIS process don't interleave writes to the same file).  The bool it carries is
   `confirmed`: whether the on-disk file has been upgraded to the new format
   this process, so a repeat append can skip ensure_new_format.

   Keyed on the cache FILE, not the theory: both things this holds are properties
   of the file.  A long-theory-name key was wrong in both directions -- same long
   name in two directories shared one `confirmed` flag (a stale true skips
   ensure_new_format and appends frames onto a foreign file, losing that run's
   records), while two different long names whose SHORT names collide in one
   directory share a file yet got two different mutexes.

   NEVER evicted, deliberately.  This var IS the mutex: dropping it while another
   thread sits inside `Synchronized.change v` lets the next store_append_lock
   mint a fresh var, so two threads then append unserialised -- reachable via the
   async at_end branch.  Deleting while HOLDING v does not help either, since the
   blocked thread already has the reference; a safe eviction would need
   refcounting the holders.  So the table grows with the number of distinct cache
   files touched, and a path key grows it faster than a name key did (Isa-REPL
   gives every client connection its own base_dir while clients reuse one scratch
   theory name).  That is the price of correctness here, recorded rather than
   hidden. *)

(* Strhashtab is MUTABLE, so unlike a Symtab-in-a-Synchronized.var it is not
   thread-safe by construction: the lookup-or-insert below is a compound
   operation and must happen inside `append_locks_guard`, or two threads racing
   on a fresh key would mint two locks for one file and append unserialised.
   Nothing outside this function may touch the table. *)
val append_locks : bool Synchronized.var Strhashtab.table = Strhashtab.empty 16

val append_locks_guard : unit Synchronized.var =
  Synchronized.var \<^unchecked_name>\<open>phi_store.append_locks\<close> ()

fun store_append_lock key =
  Synchronized.change_result append_locks_guard (fn () =>
    (case Strhashtab.lookup append_locks key of
       SOME v => (v, ())
     | NONE =>
         let val v = Synchronized.var ("phi_store.append." ^ key) false
          in Strhashtab.update append_locks (key, v); (v, ()) end))

(* The warning is emitted at most once per LOCATION, not once per theory or per
   proof: it is the directory the user has to fix, and a theory can reach a write
   site many times.  warned_dirs is a leaf lock (probe_writable takes none), so it
   adds no cycle to the v -> openning_stores order below. *)
val warned_dirs : unit Symtab.table Synchronized.var =
  Synchronized.var \<^unchecked_name>\<open>phi_store.warned_dirs\<close> Symtab.empty

fun warn_not_writable thy =
  let val dir = Path.implode (Resources.master_directory thy)
   in if Synchronized.change_result warned_dirs (fn tab =>
           (Symtab.defined tab dir, Symtab.update (dir, ()) tab))
      then ()
      else warning ("Proof cache for theory " ^ Context.theory_name {long=true} thy ^
                    " is not writable (" ^ Path.print (store_path thy) ^
                    "); cached proofs will be read but not recorded.")
  end

(* Identifies the cache FILE, and is used ONLY as the append-lock key -- never
   dereferenced, never opened, never written anywhere.  So the only property that
   matters is: same file <-> same string.

   Normalised on every use rather than taken as spelled, so two spellings of one
   directory cannot yield two locks for one file and let appends interleave.

   File.standard_path = Path.implode o Path.expand, and expand is what does the
   work: begin_theory stores File.symbolic_path master_dir (resources.ML:314-318
   in begin_theory), and with `~` in ISABELLE_DIRECTORIES almost every
   master_dir here comes out variable-rooted -- `~/Current/...`, for which
   Path.is_absolute is FALSE.  expand resolves $USER_HOME / $ISABELLE_HOME /
   $AFP to a root, so those canonicalise fully.  That is the common case, and
   the one a bare Path.implode would have got wrong.

   Deliberately NOT File.absolute_path, which differs only by resolving a
   genuinely relative path against OS.FileSys.getDir ().  That is the one thing
   we must not do: Isa-REPL chdirs per master_dir group while loading
   (REPL.ML:376), process-globally, so a cwd-dependent key could give ONE theory
   two keys at two moments -- splitting its own lock and interleaving appends for
   real.  A stable key with a coarse alias is strictly better than an unstable
   one.  Isa-REPL now absolutises its base dir on entry (Server.ML `startup` and
   the \x05file handler), so a genuinely relative master_dir should not arise;
   expand-only normalisation here is the defence that holds even if one does. *)
fun store_file_key thy = File.standard_path (store_path thy)

(* NOT memoised, deliberately.  Measured on this machine: the probe is 10.4 us
   and a memo lookup 0.24 us, against a call site that only runs when a proof is
   about to be WRITTEN -- i.e. right after a sledgehammer success (seconds) and
   right before a file append.  Saving 10 us there is unmeasurable, while the
   memo cost real correctness: a verdict cached under one key poisoned another
   location, a `chmod u+w` could not take effect until the entry was evicted, and
   the table grew without bound.  Probing every time makes all of that vanish and
   is what a user expects -- fix the permissions, caching resumes at once. *)
fun store_is_writable thy =
  let val ok = probe_writable thy
   in if ok then () else warn_not_writable thy; ok end

(* The funnel of every durable write: run `body ()` only if the cache location
   is writable, and answer `fallback` instead of letting a filesystem failure
   escape into the proof -- a cache is an optimisation, not a proof obligation.
   The body runs with interrupts held off, so an interrupt never stops a write
   half way -- above all, never leaves a compaction temp file behind.  \<^try>
   re-raises interrupts, so this stays safe under the Timeout that wraps
   sledgehammer. *)
fun try_write thy fallback body =
  if not (store_is_writable thy) then fallback
  else \<^try>\<open>
    Thread_Attributes.uninterruptible_body (fn _ => body ())
    catch _ => fallback\<close>
    (* Nothing to demote: the verdict is re-probed on the next attempt, so a
       transient failure (ENOSPC clearing, a remount, an NFS hiccup) recovers by
       itself instead of disabling the cache for the rest of the process. *)

(* One-shot migration of the pre-rename <thy>.proof-cache into <thy>.proof-store.
   Takes the in-process mutex, then goes through try_write: a read-only or
   otherwise unwritable location simply does not migrate (the read path keeps
   falling back to the legacy file there).  The old file stays, never deleted.

   RE-CHECKING under the mutex is the point: between the fast-path test and the
   mutex another thread may have migrated AND appended new records, and renaming
   our own stale snapshot over that would drop them.

   read_file_state_exn, not the degrading reader: a reader that answers
   empty_store on an I/O failure would hand write_state_new an empty table and
   silently write the legacy content away.

   CALL IT from the four public entry points only, at the very top of their
   bodies (get_store only when it loads) -- NEVER from load_store_raw /
   get_store_i (lock order is v -> openning_stores; calling it there closes the
   cycle) and never inside append_record's or compact_store's
   `Synchronized.change v` body (that var is not reentrant). *)
fun migrate_legacy thy =
  let val new_path = store_path thy
      val old_path = legacy_cache_path thy
      val v = store_append_lock (store_file_key thy)
   in if File.is_file new_path orelse not (File.is_file old_path)
      then ()                                          (* fast path, no lock *)
      else Synchronized.change v (fn confirmed =>
        try_write thy confirmed (fn () =>
          (if File.is_file new_path then ()
           else write_state_new new_path (#proofs (read_file_state_exn old_path));
           confirmed)))
  end

(* Before appending, if the on-disk file exists but is NOT in the new format
   (an old/incompatible/corrupt file), discard it so we never append binary
   frames onto foreign content. No backward compatibility. Reached only from
   inside append_record's guarded body -- do NOT call it from a read path, its
   File.rm succeeds even on a read-only cache file. *)
fun ensure_new_format path =
  let val hdr = read_header path 4
   in if hdr = "" orelse is_new_format hdr then () else File.rm path end

(* The funnel for record appends (proofs and tombstones). In-process mutex
   (per-file var) -> try_write -> append one framed record. The mutex is held
   across the entire (buffered) File.append, so the frames of two threads can
   never interleave; a crash mid-frame is recovered by crc on next load. The
   mutex is taken even when the location is not writable -- it carries the
   `confirmed` flag and the invalidate/append ordering. On failure we return the
   INCOMING `confirmed`: a confirmed format stays confirmed, an unconfirmed one
   is not falsely upgraded. *)
fun append_record thy bytes =
  let val path = store_path thy
      val v = store_append_lock (store_file_key thy)
   in Synchronized.change v (fn confirmed =>
        try_write thy confirmed (fn () =>
          ((if confirmed then () else ensure_new_format path);
           File.append path bytes;
           true)))
  end

(* Compaction: under the mutex, re-read the file (capturing every append and
   tombstone so far), replay to the deduped live set, and -- if `worth` says so
   of the file and that set -- atomically rewrite as a fresh new-format file.
   Goes through try_write like append_record -- this is what protects the
   theory-end work below (the end wrapper's deferred Future.forks branch, the
   consolidation hook), which would otherwise surface an IO.Io as a spurious
   error long after the theory has finished. *)
fun compact_store worth thy =
  let val path = store_path thy
      val v = store_append_lock (store_file_key thy)
   in Synchronized.change v (fn confirmed =>
        try_write thy confirmed (fn () =>
          (if File.is_file path then
             let val proofs = #proofs (read_file_state_exn path)
              in if worth path proofs then write_state_new path proofs else () end
           else ();
           true)))
  end

(* Beside its store, every open theory carries one more table: what THIS session
   has already written under each key.  It is what separates a real key
   collision -- two different obligations reaching one proof id -- from an
   ordinary cross-build update of a key that was merely read off the file.
   Asking `proofs` instead would report every such update as a collision.

   It holds a digest and a few leading characters, never the proof text: an
   aoa_replay blob runs to hundreds of thousands of characters, and this table
   lives as long as the theory does.

   It is monotone within the session, and deliberately NOT derived from
   `proofs`.  `proofs` loses a key to store_invalidate_proof, and the main
   collision path runs straight through that loss (L2 hit -> replay fails ->
   tombstone -> rewrite), so a mark kept in `proofs` would erase its own
   evidence and the collision count would be a constant zero.  Hence
   store_invalidate_proof, force_reload and invalidate_store all leave it
   alone; close_store drops it whenever the theory is begun again in this
   process (a re-executed header, a changed import, a reload), at theory end
   and when the theory is consolidated.  A PIDE evaluation cancelled
   mid-theory and resumed does not begin the theory again, so one stale mark
   can survive there and cost at most one spurious warning.

   A write that leaves the live record byte-identical installs nothing, and
   marks nothing either.  A writer that rewrites its own key by design
   (rewrites = true) is neither checked against this table nor marked in it.

   The whole mechanism is a debugging aid for the key mint and runs only
   under ML_debugger, read at each write: a normal build computes no digest
   and keeps no marks. *)
type mark = {digest: Hasher.digest, head: string, ms: int}
  (*ms: standard-machine wall time, display only, like head*)
type written = mark Symtab.table

(*the head is the text's beginning with its blanks rendered as single spaces,
  so the warning stays four lines on the multi-part texts the solver composes*)
val proof_head_len = 120
fun proof_mark (t : times, text) : mark =
  {digest = Hasher.string text,
   head = Symbol.beginning proof_head_len (Symbol.explode text),
   ms = Time.toMilliseconds (#wall t)}

fun written_of tab name =
  case Symtab.lookup tab name of SOME (_, _, w) => w | NONE => Symtab.empty

(*the bool: whether this evaluation appended a frame, or removed the file*)
val openning_stores : (store * bool * written) Symtab.table Synchronized.var
  = Synchronized.var "\<phi>-System.openning_stores" Symtab.empty

fun open_entry thy =
  Symtab.lookup (Synchronized.value openning_stores) (Context.theory_name {long=true} thy)

(* Read fallback: where migration could not run (an unwritable location) the new
   file simply is not there, and the legacy one still holds every record -- so
   read it rather than come up empty.  Deliberately NOT inside migrate_legacy's
   guard: this path takes no lock and must stay callable from get_store_i. *)
fun load_store_raw thy =
  let val path = store_path thy
      val path = if File.is_file path then path else legacy_cache_path thy
   in read_file_state path end

fun force_reload thy =
 (migrate_legacy thy;                                        (*D44: outside the critical section*)
  Synchronized.change_result openning_stores (fn tab =>
    let val name = Context.theory_name {long=true} thy
        val c = load_store_raw thy
        (*re-reading the file says nothing about what this session wrote or appended*)
        val (appended, w) = case Symtab.lookup tab name of SOME (_, a, w) => (a, w)
                                                         | NONE => (false, Symtab.empty)
     in (c, Symtab.update (name, (c, appended, w)) tab) end ))

(*The whole entry, for the writer that needs the written table too; get_store_i
  is the same thing for the readers that only want the store.*)
fun get_entry_i thy tab =
  case Symtab.lookup tab (Context.theory_name {long=true} thy)
      of SOME e => (e, tab)
       | _ => let val e = (load_store_raw thy, false, Symtab.empty)
               in (e, Symtab.update_new (Context.theory_name {long=true} thy, e) tab) end

fun get_store_i thy tab =
  let val ((c, _, _), tab') = get_entry_i thy tab in (c, tab') end

(*A table already loaded answers without touching a file.*)
fun get_store thy =
  case open_entry thy of
    SOME (c, _, _) => c
  | NONE => (migrate_legacy thy;                             (*D44*)
             Synchronized.change_result openning_stores (get_store_i thy))

(*The async proof tasks registered in each theory's evaluation: its end waits
  for them before end_store.  Registering touches no file.*)
val async_tasks : Task_Queue.task list Symtab.table Synchronized.var
  = Synchronized.var "\<phi>-System.async_tasks" Symtab.empty

fun register_async_task task thy =
  Synchronized.change async_tasks (Symtab.cons_list (Context.theory_name {long=true} thy, task))

fun registered_async_tasks thy =
  Symtab.lookup_list (Synchronized.value async_tasks) (Context.theory_name {long=true} thy)

fun forget_async_tasks tasks thy =
  let val name = Context.theory_name {long=true} thy
   in Synchronized.change async_tasks
        (fold (fn task => Symtab.remove_list Task_Queue.eq_task (name, task)) tasks) end

(* Persistence is now continuous (each update appends immediately), so storing
   is just compaction; closing just drops the in-memory entry. *)
fun compact_and_store thy = compact_store (K (K true)) thy

fun close_store thy =
  (* Only the in-memory proof table is per-theory state to drop here.  There is no
     writability verdict to evict any more (it is probed, not cached), and the
     append lock must NOT be evicted -- see store_append_lock.
     Dropping the entry drops the written table with it, and that is deliberate:
     it is what makes "this session" mean "this theory, start to end". *)
  Synchronized.change openning_stores
    (Symtab.delete_safe (Context.theory_name {long=true} thy))

(* Drop the data file and reset the in-memory entry as ONE per-theory critical
   section (under the same `v` that serialises appends), so a concurrent append
   cannot slip between the disk-rm and the memory-reset. Lock order here is
   v -> openning_stores; nothing acquires v while holding
   openning_stores, so there is no cycle. The in-memory half is unconditional:
   when the disk half is skipped, a bad cached proof is still dropped for this
   session, we merely cannot record the tombstone durably. *)
fun invalidate_store thy =
  (* two keys: the mutex/flag is per cache FILE, the openning_stores entry below
     is per theory. *)
  let val name = Context.theory_name {long=true} thy in
  Synchronized.change (store_append_lock (store_file_key thy)) (fn _ =>
    (try_write thy () (fn () =>
       if File.is_file (store_path thy) then File.rm (store_path thy) else ());
     Synchronized.change openning_stores (fn tab =>
       (*dropping the data does not un-write what this session wrote*)
       Symtab.update (name, (empty_store, true, written_of tab name)) tab);
     false))
  end

fun get_cached_proof thy id =
  Option.map (fn r => (#time r, #proof r)) (Symtab.lookup (#proofs (get_store thy)) id)

fun get_cached_proof_by_hash thy h = Hasher.Tab.lookup (#by_hash (get_store thy)) h

fun collision_message id (old : mark) (new : mark) =
  "Proof store: two different proofs were written under one proof id in this session.\n\
  \  id: " ^ id ^ "\n\
  \  first (" ^ string_of_int (#ms old) ^ " ms): " ^ #head old ^ "\n\
  \  now (" ^ string_of_int (#ms new) ^ " ms): " ^ #head new

(*The collision marks cannot stop a key collision, only make the write that
  produces one say so on the spot, instead of leaving it to surface days later
  in another theory as an unexplained replay failure.  They sit at the single
  point every writer goes through, so they also see the writers that a Post_App
  probe hook structurally cannot (holds_fact, led_future_proof).

  update_cached_proof asks two questions of two different tables on purpose --
  the reasons are with the declaration of `written` above.  The byte-identical
  skip additionally drops the benign duplicate appends of the rw_access retry
  path.

  The time in `s` must ALREADY be standard-machine time: a caller that MEASURED
  it passes it through standard_time first, a caller that COPIES a stored
  record passes it on unchanged.  Normalising here instead would double-divide
  the measuring callers, which (per the time-semantics rule) do it themselves
  before handing the record over.*)
fun update_cached_proof thy {id, hash, rewrites} s =
 (migrate_legacy thy;                                        (*D44: a write can be the first touch*)
  let val name = Context.theory_name {long=true} thy
      (*the collision marks are a debugging aid: computed, kept and compared
        only under ML_debugger -- its value at the time of this write -- and
        never for a writer that rewrites its own key*)
      val mark = if rewrites orelse not (Config.get_global thy ML_Options.debugger) then NONE
                 else SOME (proof_mark s)
      val r = {hash = hash, time = #1 s, proof = #2 s} : proof_record
      (*The message is built inside the critical section but emitted outside it:
        output synchronises on its own, and this section already serialises the
        concurrent writers (\<phi>SH.record_proof, hammer_or_AoA_store_write).*)
      val (do_append, msg) =
        Synchronized.change_result openning_stores (fn tab =>
          let val ((c, _, w), tab') = get_entry_i thy tab
              (*the whole record, time included: a skipped write then leaves
                proofs[id] byte-identical, so the frame it would append is
                redundant*)
              val live_and_identical = Symtab.lookup (#proofs c) id = SOME r
           in if live_and_identical
              then ((false, NONE), tab')
              else let val msg = case (mark, Symtab.lookup w id)
                                   of (SOME m, SOME old) =>
                                        if #digest old = #digest m then NONE
                                        else SOME (collision_message id old m)
                                    | _ => NONE
                       val w' = case mark of SOME m => Symtab.update (id, m) w | NONE => w
                    in ((true, msg),
                        Symtab.update (name, (store_update_proof (id, r) c, true, w')) tab')
                   end
          end)
      val _ = case msg of SOME m => warning m | NONE => ()
   in if do_append then append_record thy (put_frame id r) else ()
  end)

fun report_cache_is_outdated warn thy =
  if warn
  then warning ("Proof cache for theory " ^ Context.theory_name {long=true} thy ^ " is outdated!")
  else ()

fun invalidate_proof_cache warn id thy =
 (report_cache_is_outdated warn thy;
  migrate_legacy thy;                                        (*D44*)
  Synchronized.change openning_stores (fn tab =>
    let val (_, tab') = get_store_i thy tab
     in Symtab.map_entry (Context.theory_name {long=true} thy)
                         (*w survives: this is the very path a collision takes,
                           and a mark dropped here is evidence destroyed*)
                         (fn (c, _, w) => (store_invalidate_proof id c, true, w)) tab'
    end);
  append_record thy (encode_tombstone id))

(*Narrows an entry that exists: only reachable after get_cached_proof_by_hash
  answered SOME.  An entry already dropped by close_store needs nothing --
  by_hash is memory only and the next load rebuilds it from the frames.*)
fun invalidate_proof_cache_by_hash h thy =
  Synchronized.change openning_stores
    (Symtab.map_entry (Context.theory_name {long=true} thy)
       (fn (c, f, w) => (store_forget_hash h c, f, w)))

(** Document_ID of each construct to detect if caches are invalid **)
(*
val doc_ids : string Phi_ID.Tab.table Synchronized.var
      = Synchronized.var "\<phi>-System.doc_ids" Phi_ID.Tab.empty

fun check_cache' construct doc_id thy =
  let fun clean_tab tab =
            Phi_ID.Tab.fold (fn (k,_) =>
              if Phi_ID.dep' construct k
              then Phi_ID.Tab.delete k
              else I) tab tab
   in if null (snd construct)
         orelse (Synchronized.change_result doc_ids (fn tab =>
            case Phi_ID.Tab.lookup tab construct
              of SOME id' =>
                  if id' = doc_id
                  then (true , tab)
                  else (false, Phi_ID.Tab.update (construct, doc_id) (clean_tab tab))
               | _ =>  (true , Phi_ID.Tab.update (construct, doc_id) tab)))
      then ()
      else invalidate_proof_cache (Phi_ID.encode construct) thy
  end

fun check_cache doc_id ctxt =
  case Phi_ID.get ctxt
    of SOME phid => check_cache' phid doc_id (Proof_Context.theory_of ctxt)
     | _ => () *)

(*TODO: maybe we need some way to clean up unused cache entries.*)


(* The store's work at theory end, and again when the theory is consolidated.
   Only an evaluation that appended compacts, and only if that at least halves
   the file: tested first on the table in memory, and decided on the file read
   again. *)
fun end_store thy =
 ((case open_entry thy of
     SOME (c, true, _) =>
       if halves (store_path thy) (#proofs c) then compact_store halves thy else ()
   | _ => ());
  close_store thy)

(* Theory.end_theory repeats the end wrappers until a pass changes nothing; the
   flag makes end_store run once per theory end, as Global_Theory's own end
   wrapper does. *)
structure Store_Ended = Theory_Data
(
  type T = bool
  val empty = false
  val merge = K false
)

(* The end wrapper defers end_store until the async proof tasks registered via
   register_async_task have finished, so that their appends land first.  A later
   use of the store opens the entry again; see the hook below. *)
val _ = Theory.setup (Theory.at_end (fn thy =>
  if Store_Ended.get thy then NONE
  else
   ((case registered_async_tasks thy of
       [] => end_store thy
     | tasks =>
         ignore (Future.forks {name = \<^unchecked_name>\<open>\<phi>System.compact_store\<close>, group = NONE,
                               deps = tasks, pri = 1, interrupts = false}
                   [fn () => (end_store thy; forget_async_tasks tasks thy)]));
    SOME (Store_Ended.put true thy))))

(* When a theory is begun again in this process, drop whatever its earlier
   evaluation left in memory -- its store table, its collision marks and its
   registered tasks -- so that they do not pass for this evaluation's; the store
   reloads from the file on first use.  (A PIDE evaluation cancelled mid-theory
   and resumed does not begin the theory again: see `written`.) *)
val _ = Theory.setup (Theory.at_begin (fn thy =>
 (close_store thy;
  Synchronized.change async_tasks (Symtab.delete_safe (Context.theory_name {long=true} thy));
  if Store_Ended.get thy then SOME (Store_Ended.put false thy) else NONE)))

(* Proofs that Isabelle forks use the store after the end wrapper and open the
   entry again.  They are finished when the theory is consolidated: end_store
   once more.  With no entry it does nothing. *)
val _ = (Theory.setup o Thy_Presentation.add_hook) (K end_store)

(* Guard the factor: timeout_scale is a user-settable real, and 0 (or a
   negative) would blow up or negate every stored time.  Both scalings are
   built from this one factor so they are inverses by construction; stock
   Timeout.scale_time is deliberately not used for machine_time, it is the
   unguarded spelling. *)
fun timeout_factor () = Real.max (Timeout.scale (), 0.001)
val standard_time = map_times (fn t => Time.scale (1.0 / timeout_factor ()) t)
val machine_time = map_times (fn t => Time.scale (timeout_factor ()) t)

type proof = string
type replay_limits = {thread_cpu: Time.time, wall: Time.time option}
fun replay_limits_with slack ({thread_cpu, wall} : times) =
  let val wall_cap = Time.scale 2.0 wall + Time.fromSeconds 3
   in {thread_cpu = Time.scale 1.5 thread_cpu + slack, wall = SOME wall_cap} : replay_limits end
val replay_limits = replay_limits_with (Time.fromSeconds 1)

fun timing f x =
  let val ({thread_cpu, elapsed, ...}, y) = Thread_CPU.timing f x
  in ({thread_cpu = the_default elapsed thread_cpu, wall = elapsed}, y) end

(*** The lookup ***)

datatype store_access = Read_Only | Maintain | Maintain_And_Promote

fun lookup_cached_proof {id, hash, access} replay (cs as (ctxt, _)) =
  let
    val thy = Proof_Context.theory_of ctxt
    val maintain = access <> Read_Only
    fun replayed s = Option.map (pair s) (replay cs s handle Timeout.TIMEOUT _ => NONE)
    fun miss failed = (if null failed then tracing ("Proof store miss, " ^ id) else (); (NONE, failed))
    (*step 2: `failed` holds the record step 1 gave up on*)
    fun by_hash failed =
      case hash of
        NONE => miss failed
      | SOME h =>
          case get_cached_proof_by_hash thy h of
            NONE => miss failed
          | SOME s =>
              (tracing ("[store] hash HIT for " ^ Hasher.hex h);
               case if member (op =) failed s then NONE else replayed s of
                 SOME r =>
                   ((if access = Maintain_And_Promote
                     then update_cached_proof thy {id = id, hash = SOME h, rewrites = false} s
                     else ());
                    (SOME r, failed))
               | NONE =>
                   ((if maintain then invalidate_proof_cache_by_hash h thy else ());
                    miss (distinct (op =) (failed @ [s]))))
  in (*step 1: the id*)
    case get_cached_proof thy id of
      NONE => (tracing ("[store] MISS for id " ^ quote id); by_hash [])
    | SOME s =>
        (tracing ("[store] HIT for id " ^ quote id);
         case replayed s of
           SOME r => (SOME r, [])
         | NONE => ((if maintain then invalidate_proof_cache true id thy else ()); by_hash [s]))
  end

end
