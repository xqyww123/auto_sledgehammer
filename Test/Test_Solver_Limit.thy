theory Test_Solver_Limit
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

text \<open>
  An SMT solver that a replay starts carries its own limit, 10 s above the caller's, so that it
  stops even if nobody kills it.  A method sees that limit in its static context; the context
  handed back keeps the caller's \<open>smt_timeout\<close>.
\<close>

ML \<open>
fun assert b msg = if b then () else error ("FAIL: " ^ msg)
(*the smt_timeout that the method below saw in its static context*)
val seen = Unsynchronized.ref ~1.0
\<close>

method_setup smt_limit_probe =
  \<open>Scan.succeed (fn ctxt =>
    SIMPLE_METHOD (fn st => (seen := Config.get ctxt SMT_Config.timeout; Seq.single st)))\<close>
  "record the smt_timeout of the static context, then leave the goal as it is"

ML \<open>
val kws = Thy_Header.get_keywords' \<^context>
val ctxt0 = \<^context>
val caller = Config.get ctxt0 SMT_Config.timeout
val prop = \<^prop>\<open>(x::nat) + 0 = x\<close>
val text = "smt_limit_probe, simp"

fun replay wall ctxt =
  (seen := ~1.0;
   Phi_Sledgehammer_Solver.eval_prf_str kws 1 {thread_cpu = Time.zeroTime, wall = wall} text
     (ctxt, Goal.init (Thm.cterm_of ctxt prop)) |> #2 |> #1)

(*1: eval_prf_str: the wall limit + 10 s; the context handed back is the caller's*)
val ctxt1 = replay (SOME (seconds 7.0)) ctxt0
val _ = assert (Real.== (!seen, 17.0)) "1: limit 17 s"
val _ = assert (Real.== (Config.get ctxt1 SMT_Config.timeout, caller)) "1: context handed back"

(*2: a smaller smt_timeout already in force is kept*)
val _ = replay (SOME (seconds 7.0)) (Config.put SMT_Config.timeout 3.0 ctxt0)
val _ = assert (Real.== (!seen, 3.0)) "2: smaller limit kept"

(*3: eval_prf_str_stat: its timeout + 10 s; the state handed back keeps smt_timeout*)
val _ = seen := ~1.0
val (_, st3) =
  Phi_Sledgehammer_Solver.eval_prf_str_stat kws 5 NONE text
    (Proof.theorem NONE (K I) [[(prop, [])]] ctxt0)
val _ = assert (Real.== (!seen, 15.0)) "3: limit 15 s"
val _ = assert (Real.== (Config.get (Proof.context_of st3) SMT_Config.timeout, caller))
  "3: state handed back"

(*4: no limit puts none*)
val _ = replay (SOME Time.zeroTime) ctxt0
val _ = assert (Real.== (!seen, caller)) "4: no limit"
\<close>

end
