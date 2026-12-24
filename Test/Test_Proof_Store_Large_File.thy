theory Test_Proof_Store_Large_File
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

text \<open>
  The proof store read frame by frame from a stream, and a store larger than the
  longest string of Isabelle's default Poly/ML (\<open>String.maxSize\<close>, about 64 MiB).
  The store tests write files of about 73 MB; each temporary directory is removed
  when its block ends.
\<close>

ML \<open>
structure F = Proof_Store_Format
structure S = Phi_Proof_Store

fun assert b msg = if b then () else error ("FAIL: " ^ msg)
fun digest s = Hasher.string s

(*BinPrimIO.openVector reads one byte per chunk, so a scan of it crosses every chunk boundary*)
fun stream_of s =
  BinIO.mkInstream (BinIO.StreamIO.mkInstream (BinPrimIO.openVector (Byte.stringToBytes s),
                                               Word8Vector.fromList []))
fun scan s = rev (F.scan cons (stream_of s) [])

fun record id n = F.PUT {id = id, hash = SOME (digest id), cpu_ms = n, wall_ms = n + 1,
                         proof = replicate_string n "p"}
val frame_of = F.frame o F.encode_record
fun changed s i d =
  String.substring (s, 0, i) ^ String.str (Char.chr ((Char.ord (String.sub (s, i)) + d) mod 256))
  ^ String.extract (s, i + 1, NONE)
\<close>

section \<open>Scanner: A1-A11\<close>

ML \<open>
val six = [record "a" 3, F.TOMB "a", record "b" 40, record "c" 0, record "a" 17, F.TOMB "zz"]
val six_frames = map frame_of six
val buf = implode six_frames
(*the end offset of each frame, paired with its record*)
val ends = fst (fold_map (fn (r, f) => fn e => ((r, e + size f), e + size f)) (six ~~ six_frames) 0)

(*A1: a mixed buffer reads in file order; the buffer followed by itself reads twice over*)
val _ = assert (scan buf = six) "A1 file order"
val _ = assert (scan (buf ^ buf) = six @ six) "A1 the merge driver's output"

(*A2: every prefix yields the records of the frames wholly inside it*)
val _ = List.app (fn n =>
          assert (scan (String.substring (buf, 0, n)) = map #1 (filter (fn (_, e) => e <= n) ends))
            ("A2 prefix " ^ string_of_int n))
        (0 upto size buf)

(*A3: each single byte changed: a byte of the first magic yields no record; any other yields
  all records but its frame's*)
fun frame_at i = find_index (fn (_, e) => i < e) ends
val _ = List.app (fn i => List.app (fn d =>
          assert (scan (changed buf i d)
                  = (if i < 4 then [] else map #1 (nth_drop (frame_at i) ends)))
            ("A3 byte " ^ string_of_int i ^ " + " ^ string_of_int d))
          [1, 128, 255])
        (0 upto size buf - 1)

(*A4: a sound frame whose proof holds another frame's bytes yields one record; the same outer
  frame damaged yields the inner record*)
val inner = record "inner" 9
val outer = F.encode_put {id = "outer", hash = NONE, cpu_ms = 1, wall_ms = 2,
                          proof = "x" ^ frame_of inner ^ "y"}
val _ = assert (map (fn F.PUT {id, ...} => id | F.TOMB id => id)
                    (scan (frame_of (record "a" 3) ^ outer ^ frame_of (record "b" 4)))
                = ["a", "outer", "b"]) "A4 sound outer frame"
val _ = assert (scan (frame_of (record "a" 3) ^ changed outer 9 1 ^ frame_of (record "b" 4))
                = [record "a" 3, inner, record "b" 4]) "A4 damaged outer frame"

(*A5: behind a magic, a length that overruns the buffer by one byte: skipped, the frames around read*)
val tail = frame_of (record "b" 4)
val overrun = F.MAGIC ^ F.be32 (Word32.fromInt (size tail + 1)) ^ F.be32 0w0
val _ = assert (scan (frame_of (record "a" 3) ^ overrun ^ tail)
                = [record "a" 3, record "b" 4]) "A5 overrun"

(*A6: no magic at the start; an empty buffer; the magic alone*)
val _ = assert (null (scan ("garbage" ^ buf))) "A6 no magic at the start"
val _ = assert (null (scan "")) "A6 empty"
val _ = assert (null (scan F.MAGIC)) "A6 the magic alone"

(*A7: a framed payload that does not decode: skipped, the next frame read*)
val _ = assert (scan (frame_of (record "a" 3) ^ F.frame "\255\255\255garbage" ^ frame_of (record "b" 4))
                = [record "a" 3, record "b" 4]) "A7 undecodable"

(*A8: a stream that fails after any prefix makes the scan raise, never answer what it read*)
fun failing prefix =
  BinIO.mkInstream (BinIO.StreamIO.mkInstream (BinPrimIO.RD {
    name = "failing", chunkSize = 1, readVec = SOME (fn _ => raise Fail "EIO"), readArr = NONE,
    readVecNB = NONE, readArrNB = NONE, block = NONE, canInput = NONE, avail = fn () => NONE,
    getPos = NONE, setPos = NONE, endPos = NONE, verifyPos = NONE, close = fn () => (),
    ioDesc = NONE}, Byte.stringToBytes prefix))
val _ = List.app (fn k =>
          assert (not (can (F.scan cons (failing (String.substring (buf, 0, k)))) []))
            ("A8 prefix " ^ string_of_int k))
        (0 upto size buf)
\<close>

text \<open>
  The length guard (\<open>len > String.maxSize - 4\<close>) can be seen only with more than
  \<open>String.maxSize\<close> bytes behind the header, because \<open>inputN\<close> reads to the end of
  the stream for any non-negative count; its case is in B1.
\<close>

ML \<open>
(*the crc as 4147fec computed it, a Word32 register*)
local
  val crc_table : Word32.word Vector.vector =
    Vector.tabulate (256, fn n =>
      let fun loop (c, 0) = c
            | loop (c, k) =
                loop (if Word32.andb (c, 0w1) = 0w1
                      then Word32.xorb (0wxEDB88320, Word32.>> (c, 0w1))
                      else Word32.>> (c, 0w1), k - 1)
       in loop (Word32.fromInt n, 8) end)
in
fun crc32_reference (s : string) : Word32.word =
  Word32.xorb (
    Word8Vector.foldl (fn (b, c) =>
        Word32.xorb (Word32.>> (c, 0w8),
          Vector.sub (crc_table,
            Word32.toInt (Word32.andb (Word32.xorb (c, Word32.fromInt (Word8.toInt b)), 0wxFF)))))
      0wxFFFFFFFF (Byte.stringToBytes s),
    0wxFFFFFFFF)
end

(*A9: the standard check value; nothing to sum*)
val _ = assert (F.crc32 ["123456789"] = 0wxCBF43926) "A9 check value"
val _ = assert (F.crc32 [] = 0w0 andalso F.crc32 [""] = 0w0) "A9 empty"

(*A10: every prefix of a buffer that holds every byte value, whole and cut in two at every position*)
val every_byte = String.implode (map (fn i => Char.chr ((i * 167 + 13) mod 256)) (0 upto 299))
val _ = List.app (fn n =>
          let val s = String.substring (every_byte, 0, n)
              val c = crc32_reference s
           in assert (F.crc32 [s] = c) ("A10 length " ^ string_of_int n);
              List.app (fn k =>
                assert (F.crc32 [String.substring (s, 0, k), String.extract (s, k, NONE)] = c)
                  ("A10 length " ^ string_of_int n ^ " cut at " ^ string_of_int k)) (0 upto n)
          end) (0 upto 300)

(*A11: two frames as 4147fec wrote them*)
fun unhex s =
  String.implode (map (fn i => Char.chr (the (StringCvt.scanString (Int.scan StringCvt.HEX)
                                                (String.substring (s, 2 * i, 2)))))
                      (0 upto size s div 2 - 1))
val put_k = {id = "k", hash = NONE, cpu_ms = 1, wall_ms = 2, proof = "by simp"}
val put_4147fec = unhex "6ABCDEF60000001168E230E3920494A16BC0920102A762792073696D70"
val tomb_4147fec = unhex "6ABCDEF600000004E913B1909202A16B"
val _ = assert (F.encode_put put_k = put_4147fec andalso F.encode_tombstone "k" = tomb_4147fec)
          "A11 written as before"
val _ = assert (scan (put_4147fec ^ tomb_4147fec) = [F.PUT put_k, F.TOMB "k"]) "A11 read as before"
\<close>

section \<open>Store: B1-B6\<close>

ML \<open>
(*The limit in assertions is a constant, so that the theory passes on a 64-bit Poly/ML too.*)
val limit = 67108864
val mb = 1048576
fun text i = replicate_string mb (String.str (Char.chr (97 + i mod 26)))
fun put i = F.encode_put {id = "k" ^ string_of_int i, hash = SOME (digest ("g" ^ string_of_int i)),
                          cpu_ms = i, wall_ms = i + 1, proof = text i}
fun fsize p = OS.FileSys.fileSize (File.platform_path p)
fun records p = rev (F.scan_file cons p [])
fun child dir name =
  Resources.begin_theory
    {name = {node = "", master_dir = dir, theory = name}, pos = Position.none, imports = [],
     options = [], keywords = [], condition_bad = (false, ""), errors = [], initiators = []}
    [\<^theory>]
fun no_temp_file dir = forall (fn n => not (String.isSubstring ".tmp." n)) (File.read_dir dir)
\<close>

ML \<open>
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    (*B1: one PUT, a frame torn right after its magic (its length field then reads as the next
      frame's magic, 1,790,762,742), 69 more PUTs, a TOMB and a superseding PUT*)
    val thy = child dir "L"
    val p = S.store_path thy
    val _ = File.append p (put 0)
    val _ = File.append p F.MAGIC
    val _ = List.app (fn i => File.append p (put i)) (1 upto 69)
    val _ = File.append p (F.encode_tombstone "k3")
    val _ = File.append p (F.encode_put {id = "k5", hash = NONE, cpu_ms = 9, wall_ms = 9, proof = "short"})
    val size0 = fsize p
    val _ = assert (size0 > limit) "B1 the file is above the limit"
    val _ = assert (Symtab.size (#proofs (S.get_store thy)) = 69) "B1 69 live records"
    val _ = assert (S.get_cached_proof thy "k0" = SOME (S.times_of_ms (0, 1), text 0)) "B1 first record whole"
    val _ = assert (S.get_cached_proof thy "k69" = SOME (S.times_of_ms (69, 70), text 69)) "B1 last record whole"
    val _ = assert (S.get_cached_proof thy "k3" = NONE) "B1 tombstoned"
    val _ = assert (S.get_cached_proof thy "k5" = SOME (S.times_of_ms (9, 9), "short")) "B1 superseded"
    val _ = assert (S.get_cached_proof_by_hash thy (digest "g5") = SOME (S.times_of_ms (5, 6), text 5))
              "B1 the superseded text by hash"

    (*B2: compaction leaves the 69 live frames and no other byte, still above the limit*)
    val records_before = Symtab.dest (#proofs (S.get_store thy))
    val _ = S.compact_and_store thy
    val size1 = fsize p
    val live = records p
    val _ = assert (length live = 69 andalso forall (fn F.PUT _ => true | _ => false) live) "B2 the live frames"
    val _ = assert (size1 = fold (fn F.PUT r => Integer.add (size (F.encode_put r)) | _ => I) live 0)
              "B2 no other byte"
    val _ = assert (size1 > limit) "B2 still above the limit"
    val _ = assert (no_temp_file dir) "B2 no temp file"
    val _ = S.force_reload thy
    val _ = assert (Symtab.dest (#proofs (S.get_store thy)) = records_before) "B2 reload"

    (*B3: a second compaction changes no byte*)
    val old_bytes = Bytes.read p
    val _ = S.compact_and_store thy
    val _ = assert (Bytes.eq (old_bytes, Bytes.read p)) "B3 a second compaction"

    (*B4: one append, the theory's end, a fresh child*)
    val _ = S.update_cached_proof thy {id = "new", hash = NONE, rewrites = false} (S.times_of_ms (1, 2), "pn")
    val _ = assert (fsize p > size1) "B4 appended"
    val _ = Theory.end_theory thy
    val thy' = child dir "L"
    val _ = assert (S.get_cached_proof thy' "new" = SOME (S.times_of_ms (1, 2), "pn")
                    andalso Symtab.size (#proofs (S.get_store thy')) = 70) "B4 after the theory's end"
  in () end)
\<close>

ML \<open>
(*B5: a legacy file above the limit and no store file: the first touch migrates every record*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    val thy = child dir "M"
    val p = S.store_path thy
    val legacy = Path.ext "proof-cache" (Path.append dir (Path.basic "M"))
    val _ = List.app (fn i => File.append legacy (put i)) (0 upto 69)
    val legacy_bytes = Bytes.read legacy
    val _ = assert (Bytes.size legacy_bytes > limit andalso not (File.exists p)) "B5 setup"
    val _ = assert (Symtab.size (#proofs (S.get_store thy)) = 70) "B5 every record"
    val _ = assert (File.is_file p andalso length (records p) = 70) "B5 the store file holds them"
    val _ = assert (Bytes.eq (legacy_bytes, Bytes.read legacy)) "B5 the legacy file is untouched"
  in () end)
\<close>

ML \<open>
(*B6: a file writable but not readable: the degrading reader answers empty, compaction leaves the
  file as it was; readable again, it compacts*)
val _ = Isabelle_System.with_tmp_dir "proof_store" (fn dir =>
  let
    val thy = child dir "U"
    val p = S.store_path thy
    val _ = File.append p (F.encode_put {id = "u", hash = NONE, cpu_ms = 1, wall_ms = 1, proof = "old"})
    val _ = File.append p (F.encode_put {id = "u", hash = NONE, cpu_ms = 2, wall_ms = 2, proof = "new"})
    val _ = File.append p (F.encode_put {id = "v", hash = NONE, cpu_ms = 3, wall_ms = 3, proof = "gone"})
    val _ = File.append p (F.encode_tombstone "v")
    val old_bytes = Bytes.read p
    fun chmod mode = assert (Isabelle_System.bash ("chmod " ^ mode ^ " " ^ File.bash_path p) = 0)
                       ("B6 chmod " ^ mode)
    val _ = chmod "0200"
    val _ = assert (Symtab.is_empty (#proofs (S.get_store thy))) "B6 unreadable reads as empty"
    val _ = S.compact_and_store thy
    val _ = chmod "0600"
    val _ = assert (Bytes.eq (old_bytes, Bytes.read p)) "B6 compaction leaves the file as it was"
    val _ = S.compact_and_store thy
    val _ = assert (records p = [F.PUT {id = "u", hash = NONE, cpu_ms = 2, wall_ms = 2, proof = "new"}])
              "B6 readable again, it compacts"
    val _ = assert (Bytes.size (Bytes.read p) < Bytes.size old_bytes) "B6 and shrinks"
  in () end)
\<close>

end
