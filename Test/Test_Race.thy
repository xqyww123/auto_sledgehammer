theory Test_Race
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

text \<open>The race of the search branches ends by cancelling its losers, not by an exception: a lazy
  value that a loser is evaluating when another branch wins starts afresh at its next force.
  (\<open>Lazy.force_result\<close> keeps every exception but a proper interrupt, and \<open>Future.get_result\<close>
  puts the exception that ended a group in the place of a member's interrupt.)
  The tests of \<open>auto\<close> and \<open>all_auto\<close> first check that they reached this case, which needs more
  than one worker thread and another branch winning within the holder's own time limit; a failure
  of that check is not the defect.\<close>

definition HOLD :: \<open>bool \<Rightarrow> bool\<close> where \<open>HOLD P \<equiv> P\<close>
definition READ :: \<open>bool \<Rightarrow> bool\<close> where \<open>READ P \<equiv> P\<close>

ML \<open>
structure Race_Test =
struct
  structure S = Phi_Sledgehammer_Solver

  (*waits until x holds, at most 30 s*)
  fun wait x =
    ignore (Synchronized.timed_access x (fn _ => SOME (Time.now () + seconds 30.0))
      (fn true => SOME ((), true) | false => NONE))

  (*a lazy value whose first evaluation says that it has started and then goes on until it is
    interrupted (at most 30 s), recording whether a cancelled group interrupted it; a later one
    gives 42*)
  type scene = {evaluations: int Synchronized.var, started: bool Synchronized.var,
    cancelled: bool Synchronized.var, ended: bool Synchronized.var,
    taken: bool Synchronized.var, shared: int lazy}
  fun new_scene () : scene =
    let
      val evaluations = Synchronized.var "evaluations" 0
      val started = Synchronized.var "started" false
      val cancelled = Synchronized.var "cancelled" false
      val never = Synchronized.var "never" false
      fun hold_on () =
        (case Exn.capture_body (fn () => wait never) of
          Exn.Res () => ()
        | Exn.Exn exn =>
            (*a race ends by cancelling a group above the evaluating task; a branch's
              Timeout.apply or Thread_CPU.apply cancels none*)
            (Synchronized.change cancelled (K (Exn.is_interrupt exn andalso
               exists Task_Queue.is_canceled (the_list (Future.worker_group ()))));
             Exn.reraise exn))
    in
      {evaluations = evaluations, started = started, cancelled = cancelled,
       ended = Synchronized.var "ended" false, taken = Synchronized.var "taken" false,
       shared = Lazy.lazy (fn () =>
         if Synchronized.change_result evaluations (fn n => (n, n + 1)) = 0
         then (Synchronized.change started (K true); hold_on (); 0)
         else 42)}
    end
  val scene = Synchronized.var "scene" (new_scene ())
  fun reset () = Synchronized.change scene (K (new_scene ()))
  fun the_scene () = Synchronized.value scene

  (*HOLD: the first call evaluates the value and then says that this evaluation has ended; every
    other one waits until it has started, so no branch proves a goal with HOLD before a branch is
    evaluating the value*)
  fun hold (_: Proof.context) (_: cterm) =
    let val {taken, shared, started, ended, ...} = the_scene () in
      (if Synchronized.change_result taken (fn b => (not b, true))
       then Isabelle_Thread.try_finally (fn () => ignore (Lazy.force shared))
         (fn () => Synchronized.change ended (K true))
       else wait started;
       SOME @{thm HOLD_def})
    end

  (*READ: needs the value, once its first evaluation has ended*)
  fun read (_: Proof.context) (_: cterm) =
    let val {ended, shared, ...} = the_scene () in
      (wait ended; ignore (Lazy.force shared); SOME @{thm READ_def})
    end

  fun options ctxt : S.options * Proof.context =
    ({improved = true, async_mode = S.Sync, fact_override = Sledgehammer_Fact.no_fact_override,
      proof_id = NONE, timeout = SOME (Time.fromSeconds 5), read_store = SOME false,
      write_store = SOME false}, ctxt)

  fun check what ok = if ok then () else error ("Failed check: " ^ what)
end
\<close>

simproc_setup hold (\<open>HOLD P\<close>) = \<open>K Race_Test.hold\<close>
simproc_setup read (\<open>READ P\<close>) = \<open>K Race_Test.read\<close>

text \<open>Only the simprocs rewrite the two constants: no fact of the theory does.\<close>
hide_fact HOLD_def READ_def

ML \<open>
(*auto: the value that a loser was evaluating has its value after the call*)
local
  open Race_Test
  val _ = reset ()
  val (opts, ctxt) = options \<^context>
  val (_, st) = S.auto opts ctxt (Goal.init \<^cprop>\<open>HOLD ((x::nat) = x)\<close>)
  val {cancelled, ended, shared, ...} = the_scene ()
  (*the evaluation that the race interrupted can still be ending in a branch's nested task*)
  val _ = wait ended
in
  val _ = check "auto proves the goal" (Thm.no_prems st)
  val _ = check "a branch was evaluating the value when the race ended"
    (Synchronized.value cancelled)
  val _ = check "the value after the race"
    (case Lazy.force_result {strict = false} shared of Exn.Res 42 => true | _ => false)
end
\<close>

ML \<open>
(*all_auto: the second subgoal needs the value that a loser of the first race was evaluating*)
local
  open Race_Test
  val _ = reset ()
  val (opts, ctxt) = options \<^context>
  val two =
    Goal.init \<^cprop>\<open>HOLD ((x::nat) = x) &&& READ ((y::nat) = y)\<close>
    |> SINGLE (resolve_tac ctxt [@{thm Pure.conjunctionI}] 1) |> the
  val _ = check "two subgoals" (Thm.nprems_of two = 2)
  val (_, st) = S.all_auto opts ctxt two
  val {cancelled, evaluations, ...} = the_scene ()
in
  val _ = check "all_auto proves both subgoals" (Thm.no_prems st)
  val _ = check "a branch was evaluating the value when the first race ended"
    (Synchronized.value cancelled)
  val _ = check "the second race evaluated the value again"
    (Synchronized.value evaluations >= 2)
end
\<close>

ML \<open>
(*an Internal_Failure of a branch ends the call with its payload*)
local
  open Race_Test
  val (opts, ctxt) = options (Config.put S.sledgehammer_params "bogus" \<^context>)
  val payload =
    (S.auto opts ctxt (Goal.init \<^cprop>\<open>(x::nat) = y\<close>); NONE)
    handle S.Auto_Fail (S.Internal_Failure msg) => SOME msg
in
  val _ = check ("the payload of the Internal_Failure: " ^ the_default "none" payload)
    (case payload of SOME msg => String.isPrefix "Invalid auto_sledgehammer_params" msg | NONE => false)
end
\<close>

end
