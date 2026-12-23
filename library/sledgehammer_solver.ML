signature PHI_SLEDGEHAMMER_SOLVER = sig

val override_parser : Sledgehammer.fact_override parser

(* Whether the search is forked, and in which shape a failure arrives.

   Sync   -- run in the caller's thread; failure is ALWAYS a raw Auto_Fail.
             Turning that into an ERROR is the caller's business: only the caller
             knows whether it wants to observe the failure (the AoA fallback
             does, to fall back) or report it (the Isar methods do).
   Async  -- a REQUEST to fork.  `failure_msg` composes the text of every
             human-facing failure -- a fork has no other way to speak.  NONE
             takes the default renderer below, which prints the goal that was
             not proved; a layer that knows more than we do about what failed
             (Phi_Reasoners' obligation solver knows the AoA give-up banners)
             passes SOME.  `user_facing = true` asks for Execution.fork, which is
             what keeps the command displayed as running in a PIDE front-end,
             and makes BOTH the by-product future and the theorem promise fail
             as an error message; `user_facing = false` forks off PIDE with plain
             Future.forks and lets the by-product future fail with a raw
             Auto_Fail.

   The failure SHAPE is fixed by the mode; the MECHANISM is best-effort.  A
   request that cannot be honoured -- no exec id in the thread position
   (Isa-REPL), a stale one (the command was purged), a schematic variable in the
   goal or in a context assumption, proof term recording -- degrades to a plain
   fork or to synchronous execution, while still failing in the promised shape.
   What does change on degradation is WHEN the exception arrives: through the
   future at join time when the fork happened, at the call site itself when it
   did not.

   "Fails as an error message" is deliberately not "raises ERROR": Execution.fork
   wraps an escaping exception in Runtime.CONTEXT, and a joined future may wrap
   it in Par_Exn, so the constructor is not reliably matchable.  The TEXT is
   reliable -- Runtime.exn_message unwraps both.  A consumer that needs to match
   a constructor must normalise first (joins_norm is such a normaliser). *)
datatype async_mode =
    Sync
  | Async of {failure_msg : (exn -> string) option, user_facing : bool}

(* The single argument of both entry points.  There is deliberately NO
   `default_options`: every call site spells the whole record out, because SML
   records have neither defaults nor an update syntax and a silently-defaulted
   field here changes proof behaviour without a compile error.

   async_mode    -- see the datatype above.  MUST be Sync wherever the caller
                    relies on observing the failure (Auto_Fail propagating):
                    forking and observable failure are incompatible.
   proof_id      -- store key; NONE derives it from the goal (see below).
   read_store    -- governs the lookup under BOTH keys, the proof id and the
                    goal hash; NONE falls back to the enable_proof_store config.
   write_store   -- governs BOTH writes, each carrying both keys: the record
                    made when a search succeeds, and the promotion of a
                    goal-hash hit under this call's proof id.  Store
                    self-maintenance is deliberately NOT governed by either:
                    invalidate_proof_cache retires an id whose record failed to
                    replay, invalidate_proof_cache_by_hash forgets a hash entry
                    that failed to replay, each only reachable after a hit under
                    its own key, and hits are already gated by read_store. *)
type options = {improved      : bool,
                async_mode    : async_mode,
                fact_override : Sledgehammer.fact_override,
                proof_id      : Phi_Proof_Store.proof_id option,
                timeout       : Time.time option,
                read_store    : bool option,
                write_store   : bool option}

(* Single-goal entry: attacks the LEADING subgoal, keyed on it alone.
   Multi-goal entry: attacks EVERY subgoal, keyed on all of them at once, and
   records ONE entry whose text is the subgoal proofs composed --
   "((p1)[1], (p2)[1], ...)".

   The by-product comes back as a future in both, so the synchronous and the
   asynchronous case have exactly the same shape and downstream code is written
   once (synchronously it is a Future.value and joins for free).  Do NOT join it
   on the main path -- that turns async back into sync.  The times beside the
   text are the raw measurement of the replay that produced it, not the
   standard-machine times written to the store. *)
val auto     : options -> Proof.context -> thm -> (Phi_Proof_Store.times * string) future * thm
val all_auto : options -> Proof.context -> thm -> (Phi_Proof_Store.times * string) future * thm

(* f with a table of the concept cache of its own (Concept.with_concept_cache), where this
   Isabelle has the concept patch; else f. The search branches share the call's table.
   Verification starts with an empty table, as a later store replay would. *)
val with_concept_cache : (Proof.context -> 'a -> 'b) -> Proof.context -> 'a -> 'b

(* "Fail to prove the goal" followed by the pretty-printed leading subgoal.  A
   Sync caller that has to turn Auto_Fail into an ERROR needs this: Auto_Fail
   registers no pretty printer, so Runtime.exn_message renders it as the useless
   "exception Auto_Fail raised".  A text renderer only -- the control flow of the
   conversion stays with each call site.  It is also what Async's
   failure_msg = NONE falls back to. *)
val error_message : Proof.context -> thm -> string

(* Which subgoals one call of the solver `f` is expected to consume:
     Leading     -- the first premise only
     Each_Goal   -- one premise per call, repeated until none is left
     All_At_Once -- every premise in a single call
   The mode and the scope are orthogonal; the returned list has the same length
   and shape either way, only the futures differ in when they are fulfilled.
   The returned bool says whether this call ACTUALLY forked -- the `async_mode`
   argument does not, because the schematic guard can send a forked request back
   to synchronous execution. *)
datatype goal_scope = Leading | Each_Goal | All_At_Once

val async_prove : async_mode -> goal_scope
               -> (Proof.context * thm -> 'a * thm)
               -> Proof.context * thm
               -> bool * 'a future list * thm

val sledgehammer_params : string Config.T
val classical_prover_timeout : int Config.T

(* Exposed for testing: given a raw Sledgehammer proof string (e.g. "by (metis foo bar)"),
   tokenize, strip any leading `using` keyword, detect whether the tactic head is `metis`,
   and produce both the canonical proof string (as used today) and a `smt (cvc5) …`
   variant when applicable. The smt variant is always returned when `is_metis` holds;
   call sites gate on `smt_oracle` before actually evaluating it. *)
val mk_proof_candidates :
      string -> {is_metis : bool, metis_prf : string, smt_prf_opt : string option}

(* Sledgehammer on the LEADING subgoal of the state, with every other subgoal hidden from
   Sledgehammer and from the replay of what it finds.  SOME (text, state') on success:
   text proves exactly the leading subgoal and is written "(...)[1]", so it replays the same
   on a state with more subgoals; state' is the state without that subgoal.  In hasty mode,
   text is "<cheat>" and state' is obtained by cheating.  NONE when no proof that
   Sledgehammer found could be replayed. *)
val sledgehammer_leading_subgoal :
  Time.time option -> Sledgehammer.fact_override -> bool (*hasty*) -> Proof.state ->
  (string * Proof.state) option

(* Internal_Failure means "this is a bug in the engine, not a proof that got
   away" -- it must reach the user with its payload, never be relabelled as
   "could not prove the goal" and never be answered by calling a fallback
   backend.  Unknown carries a payload too, for unclassified failures that still
   go down the ordinary fallback path. *)
datatype fail_reason = Too_Many_Subgoals | Timeout | Application_Fails | Subgoal_unsolved
                     | Unknown of string
                     | Prelude_Timeout | Subgoal_Fail of term
                     | Internal_Failure of string
exception Auto_Fail of fail_reason

datatype type_of_rule = T_SIMP | T_INTRO | T_ELIM | T_DEST | T_CONG | T_SPLIT | T_IFF | T_UNKNOWN
val infer_type_of_rule : string -> thm -> type_of_rule
val chk_simp  : term -> bool
val chk_elim  : thm -> bool
val chk_split : thm -> bool
val with_rule : bool -> string -> thm -> Context.generic -> Context.generic
val should_be_inserted : Proof.context -> term -> bool

val need_standard_tac : Proof.context -> thm -> bool

val collapse_iv : Facts.interval list -> Facts.interval list

val hasty_mode : bool Config.T
val trace_replay : bool Config.T (*auto_sledgehammer_trace_replay: trace every replayed method text*)

val get_sledgehammer_params : Proof.context -> (string * string) list

val fast_mepo_max_facts : int Config.T
val fast_mepo_tac : Time.time -> Proof.context -> int -> tactic
(* The pieces fast_mepo_tac is built from, exported for FactInTime proof
   recording (AoA stage 3a, D37): the recorder needs the rendered proof text
   that fast_mepo_tac keeps internal, and the replayer for recorded texts. *)
val facts_as_mepo_lazy_facts : bool (*local facts only*) -> Proof.context
                            -> Sledgehammer_Fact.lazy_fact list
val run_mepo_and_render : Time.time -> int (*max_facts*)
                       -> Sledgehammer_Fact.lazy_fact list (*MePo pool; may be empty*)
                       -> (string * thm) list (*extra add facts*)
                       -> (string * thm) list (*del facts*)
                       -> Proof.context -> int -> thm -> thm * string * Phi_Proof_Store.times
val replay_mepo_proof : Keyword.keywords -> Phi_Proof_Store.replay_limits -> int -> string
                     -> context_state -> context_state

val eval_prf_str_stat : Keyword.keywords -> int -> (unit -> string * Proof.state) option
                     -> string -> Proof.state -> string * Proof.state

(* Replay one proof text under Thread_CPU.apply's limits; the times handed back
   are what Phi_Proof_Store.timing measured for it.  `n` is the number of LEADING
   subgoals the text is expected to close, and must be passed explicitly --
   several call sites run on a state with more subgoals than the text speaks
   for and must keep passing 1.  The protection it installs is what
   Goal.conclude later peels off; the two have to come in a pair. *)
val eval_prf_str : Keyword.keywords -> int (*protect n*) -> Phi_Proof_Store.replay_limits
                -> string -> context_state -> (Phi_Proof_Store.times * string) * context_state

end

structure Phi_Sledgehammer_Solver : PHI_SLEDGEHAMMER_SOLVER = struct

(*** Preliminaries ***)

(*Documented in the signature.*)
fun with_concept_cache f ctxt x =
  #1 (Auto_Sledgehammer_Concept_Hooks.with_concept_cache
        (fn ctxt' => fn x' => (f ctxt' x', ctxt')) ctxt x)

(*Sledgehammer's proof text names facts by their propositions and is replayed in other
  contexts: printed without the context's term bindings folded (Show_Term_Bindings)*)
val no_term_bindings = Config.put Show_Term_Bindings.show_term_bindings false

(** Options **)

(*Documented in the signature.*)
datatype async_mode =
    Sync
  | Async of {failure_msg : (exn -> string) option, user_facing : bool}

val classical_prover_timeout =
        Attrib.setup_config_int \<^binding>\<open>classical_prover_timeout\<close> (K 3)

val fast_mepo_max_facts =
  Attrib.setup_config_int \<^binding>\<open>fast_mepo_max_facts\<close> (K 32)

val sledgehammer_params_fixed = [("isar_proofs", "false")]

val sledgehammer_params = Attrib.setup_config_string \<^binding>\<open>auto_sledgehammer_params\<close> (K "")
val preplay_timeout = Attrib.setup_config_int \<^binding>\<open>auto_sledgehammer_preplay_timeout\<close> (K 10)

fun get_sledgehammer_params ctxt =
  Config.get ctxt sledgehammer_params
    |> String.tokens (fn #"," => true | _ => false)
    |> map (fn s => case String.tokens (fn #"=" => true | _ => false) s
                      of [k,v] => (Symbol.trim_blanks k, Symbol.trim_blanks v)
                       | _ => error ("Invalid auto_sledgehammer_params : " ^ s))
    |> filter (fn ("mini_use_improved_SH", _) => false
                | _ => true)
    |> (fn L => sledgehammer_params_fixed @ L)

(** Helpers **)

fun error_message ctxt sequent =
  Pretty.string_of (Pretty.chunks (
    Pretty.para "Fail to prove the goal" ::
    (case Thm.prems_of sequent
       of (x::_)
            => [Syntax.pretty_term ctxt x]
        | _ => [])))

(** Infer Type of Rule **)

datatype type_of_rule = T_SIMP | T_INTRO | T_ELIM | T_DEST | T_CONG | T_SPLIT | T_IFF | T_UNKNOWN

(* True iff the theorem's proposition mentions any class-membership constraint
   OFCLASS(_, _) anywhere (conclusion or premises). Such "of class" theorems
   (e.g. `*_class.super`, `*.intro_of_class`) have a raw Pure-prop conclusion
   `OFCLASS(?'a, c_class)` rather than `Trueprop (_::bool)`; they are useless to
   object-level proof search and, fed into `Simpdata.mk_eq` (via `chk_split` /
   `infer_type_of_rule`), make its `RS Eq_TrueI` fallback raise a raw
   `THM "RSN: no unifiers"`. We drop them at every fact entry point. *)
fun is_of_class_thm th =
  Term.exists_subterm (fn t => can Logic.dest_of_class t) (Thm.prop_of th)

fun chk_elim th =
  case Thm.concl_of th
    of \<^Const>\<open>Trueprop\<close> $ (Var C) =>
      (case Thm.prems_of th
         of (\<^Const>\<open>Trueprop\<close> $ X) :: prems =>
             is_Const (Term.head_of X) andalso
             prems
          |> forall ( Logic.strip_assums_concl
                  #> (fn \<^Const>\<open>Trueprop\<close> $ Var C' => C = C'
                       | _ => false))
          | _ => false )
     | _ => false

fun dest_eq (\<^Const>\<open>Trueprop\<close> $ X) = dest_eq X
  | dest_eq (\<^Const>\<open>HOL.eq _\<close> $ A $ B)  = SOME (A,B)
  | dest_eq (\<^Const>\<open>Pure.eq _\<close> $ A $ B) = SOME (A,B)
  | dest_eq (\<^Const>\<open>HOL.implies\<close> $ _ $ X) = dest_eq X
  | dest_eq (\<^Const>\<open>HOL.All _\<close> $ Abs (_, _, X)) = dest_eq X
  | dest_eq (Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ X) = dest_eq X
  | dest_eq _ = NONE

val chk_simp = is_some o dest_eq
fun chk_split thm =
  (case Thm.concl_of (Simpdata.mk_eq thm) of
    \<^Const_>\<open>Pure.eq _ for \<open>Var _ $ t\<close> c\<close> =>
      (case strip_comb t of
        (Const p, _) => true
      | _ => false)
  | _ => false)
  handle THM _ => false   (* Simpdata.mk_eq's `RS Eq_TrueI` fallback fails on
                             non-Trueprop (e.g. OFCLASS) conclusions *)
       | TERM _ => false; (* fastype_of: Bound when mk_eq decomposes a quantified
                             fact whose body has loose de Bruijn indices *)

local

fun chk_cong th =
    case Thm.concl_of th
      of (\<^Const>\<open>Pure.eq _\<close> $ LHS $ RHS) =>
        let exception NO in
        let val (LH, LAS) = strip_comb LHS
            val (RH, RAS) = strip_comb RHS
            val _ = if LH = RH andalso
                       length LAS = length RAS andalso
                       forall is_Var LAS andalso
                       forall is_Var RAS andalso
                       not (has_duplicates (op =) (LAS @ RAS))
                    then () else raise NO
            val prems = Thm.prems_of th
                     |> map (fn tm =>
                        case Logic.strip_assums_concl tm
                          of \<^Const>\<open>Pure.eq _\<close> $ L $ R => (L,R)
                           | _ => raise NO)
         in eq_set (op =) (prems, LAS ~~ RAS)
        end handle NO => false
        end
       | _ => false

fun lower_name name =
  let val len = size name
   in if len < 3 then NONE
   else let
      val last = String.sub (name, len - 1)
      val (suffix_len, result) =
            if last = #"I" then
              if String.sub (name, len - 2) = #"C" then (2, T_INTRO) else (1, T_INTRO)
            else if last = #"E" then (1, T_ELIM)
            else if last = #"D" then (1, T_DEST)
            else (0, T_UNKNOWN)
    in if suffix_len = 0 then NONE
    else let
      val stop = len - suffix_len
      val N = Unsynchronized.ref 0
      val i = Unsynchronized.ref 0
    in while !i < stop do (
         if Char.isUpper (String.sub (name, !i)) then N := 0 else N := !N + 1;
         i := !i + 1);
       if !N >= 2 then SOME result else NONE
    end end
  end

in

fun infer_type_of_rule name th =
  if String.isSuffix "_intro"  name orelse
     String.isSuffix ".intro"  name orelse
     String.isSuffix "_intros" name orelse
     String.isSuffix ".intros" name
     then T_INTRO
  else if String.isSuffix "_elim"  name orelse
          String.isSuffix ".elim"  name orelse
          String.isSuffix "_elims" name orelse
          String.isSuffix ".elims" name
       then T_ELIM
  else if String.isSuffix "_simp"   name orelse
          String.isSuffix ".simp"   name orelse
          String.isSuffix "_simps"  name orelse
          String.isSuffix ".simps"  name orelse
          String.isSuffix "_iff"    name orelse
          String.isSuffix "_unfold" name
       then T_SIMP
  else if String.isSuffix "_def" name then T_IFF
  else if String.isSuffix "_split"     name orelse
          String.isSuffix ".split"     name orelse
          String.isSuffix "_splits"    name orelse
          String.isSuffix ".splits"    name orelse
          String.isSuffix "_split_asm" name orelse
          String.isSuffix ".split_asm" name
       then T_SPLIT
  else if String.isSuffix "_dest" name orelse
          String.isSuffix ".dest" name
       then T_DEST
  else if String.isSuffix "_cong" name orelse
          String.isSuffix ".cong" name
       then T_CONG
  else if chk_cong th then T_CONG
  else if chk_split th then T_SPLIT
  else if chk_elim th then T_ELIM
  else if chk_simp (Thm.concl_of th) then T_SIMP
  else (case lower_name name
    of SOME ret => ret
     | NONE => T_UNKNOWN)

local
val split_add = Simplifier.attrib Splitter.add_split;
val split_del = Simplifier.attrib Splitter.del_split;

val T_INTRO_add = Classical.unsafe_intro NONE
val T_ELIM_add  = Classical.unsafe_elim  NONE
val T_DEST_add  = Classical.unsafe_dest  NONE
(* fun comb att1 att2 (c,th) =
  let val (c',th') = att1 (c,th)
      val c' = the_default c c'
      val th' = the_default th th'
   in att2 (c',th')
  end *)
in
fun modifier_of true  T_SIMP  = Simplifier.simp_add
  | modifier_of false T_SIMP  = Simplifier.simp_del
  | modifier_of true  T_INTRO = T_INTRO_add
  | modifier_of false T_INTRO = Classical.rule_del
  | modifier_of true  T_ELIM  = T_ELIM_add
  | modifier_of false T_ELIM  = Classical.rule_del
  | modifier_of true  T_DEST  = T_DEST_add
  | modifier_of false T_DEST  = Classical.rule_del
  | modifier_of true  T_CONG  = Simplifier.cong_add
  | modifier_of false T_CONG  = Classical.rule_del
  | modifier_of true  T_SPLIT = split_add
  | modifier_of false T_SPLIT = split_del
  | modifier_of true  T_IFF   = Clasimp.iff_add
  | modifier_of false T_IFF   = Clasimp.iff_del
  | modifier_of true  T_UNKNOWN = Simplifier.simp_add
  | modifier_of false T_UNKNOWN = Simplifier.simp_del

end

fun with_rule add name rule ctxt =
  Thm.apply_attribute (modifier_of add (infer_type_of_rule name rule)) rule ctxt |> snd

fun may_entail_false prop =
  let fun go_prop (Const (\<^const_name>\<open>Trueprop\<close>, _) $ t) = go t
        | go_prop (Const (\<^const_name>\<open>Pure.imp\<close>, _) $ _ $ B) = go_prop B
        | go_prop (Const (\<^const_name>\<open>Pure.all\<close>, _) $ Abs (_, _, t)) = go_prop t
        | go_prop _ = false
      and go (Const (\<^const_name>\<open>False\<close>, _)) = true
        | go (Const (\<^const_name>\<open>conj\<close>, _) $ A $ B) = go A orelse go B
        | go (Const (\<^const_name>\<open>HOL.implies\<close>, _) $ _ $ B) = go B
        | go (Const (\<^const_name>\<open>All\<close>, _) $ Abs (_, _, t)) = go t
        | go (Const (\<^const_name>\<open>Ex\<close>, _) $ Abs (_, _, t)) = go t
        | go _ = false
  in go_prop prop end

fun should_be_inserted ctxt  =
  let val is_new = Variable.is_newly_fixed ctxt (Phi_Help.outer_context ctxt)
   in fn rule =>
      may_entail_false rule orelse (
      Term.add_free_names rule []
   |> filter is_new
   |> null
   |> not)
  end

end

(** MePo-guided fastforce: defined later, after eval_prf_str / restore_ref /
    render_fastforce_src are in scope. **)

(** Does it need the standard tac? **)

fun need_standard_tac ctxt st =
  let val thy = Proof_Context.theory_of ctxt
      val (\<^Const>\<open>Trueprop\<close> $ goal) = Thm.major_prem_of st
      val Const(name, _) = head_of goal
      fun pass [] = []
        | pass ["class", x] = [x]
        | pass (h::L) = h :: pass L
      fun qchk [] = false
        | qchk ["class", _] = true
        | qchk (_::L) = qchk L
      val idts = Long_Name.explode name
      val name' = if qchk idts then Long_Name.implode (pass idts) else name
   in Locale.defined thy name'
  end handle Bind => false

(*** Adapter of Sledgehammer ***)

val silence_state =
      Proof.map_contexts (Try0_HOL.silence_methods #> Config.put SMT_Config.verbose false)

(*an SMT solver started under the result stops by itself 10 s after the caller's limit, even
  if nobody kills it; a smaller smt_timeout already in force is kept; no limit puts none*)
fun with_solver_limit NONE = I
  | with_solver_limit (SOME limit) =
      if Timeout.ignored limit then I
      else Config.map SMT_Config.timeout (fn t =>
        let val cap = Time.toReal (limit + Time.fromSeconds 10)
        in if Timeout.ignored (seconds t) then cap else Real.min (t, cap) end)

datatype fail_reason = Too_Many_Subgoals | Timeout | Application_Fails | Subgoal_unsolved
                     | Unknown of string
                     | Prelude_Timeout | Subgoal_Fail of term
                     | Internal_Failure of string
exception Auto_Fail of fail_reason

(* What Async {failure_msg = NONE} renders.  Runtime.exn_message on its own is
   not usable here: Auto_Fail carries no pretty printer, so it would print
   "exception Auto_Fail raised" and would swallow Internal_Failure's payload --
   and that payload is the entire reason that constructor exists.  `sequent` is
   the state whose leading subgoal is the goal that was not proved. *)
fun default_failure_msg _ _ (Auto_Fail (Internal_Failure msg)) = msg
  | default_failure_msg ctxt sequent (Auto_Fail _) = error_message ctxt sequent
  | default_failure_msg _ _ exn = Runtime.exn_message exn

(* Total order on failure reasons; merging several takes the MAXIMUM, and ties
   keep the first.  Internal_Failure outranks everything because a bug must not
   be hidden behind a proof-search verdict. *)
fun reason_rank (Internal_Failure _) = 7
  | reason_rank (Subgoal_Fail _)     = 6
  | reason_rank Too_Many_Subgoals    = 5
  | reason_rank Timeout              = 4
  | reason_rank Prelude_Timeout      = 3
  | reason_rank Application_Fails    = 2
  | reason_rank Subgoal_unsolved     = 1
  | reason_rank (Unknown _)          = 0

(* Classify ONE non-interrupt exception: the callers have already re-raised
   any interrupt, container components included. *)
fun classify exn =
      (Exception_Log.record_breakdown \<^unchecked_name>\<open>Phi_Sledgehammer_Solver.classify\<close> exn;
      case exn of
        Auto_Fail r       => r
      | Timeout.TIMEOUT _ => Timeout
      | _                 => Internal_Failure (Runtime.exn_message exn))

(* Turn ANY escaping exception into the engine's own vocabulary.  Install it at
   the exits of the proof-search branches and NOWHERE inside them: the engine
   uses cancellation to say "stop, someone else won", and converting that inside
   a branch would turn an interrupt into a failure.

   Par_Exn is a CONTAINER, not a kind of failure -- open it and classify the
   contents.  Never use `Par_Exn.dest exn = SOME _` as a test for "this was a
   parallel failure": an interrupt destructures to SOME [] as well.  The
   interrupt test, one level into the container, is Interrupt_Family
   (Performant_Isabelle_ML, library/accounted_timeout.ML), shared with the
   race engine and PLPR's guard race.  Do NOT substitute it into `joins_norm`
   below: its `flatten` unpacks Par_Exn RECURSIVELY, by design. *)
fun normalise exn =
  (Exception_Log.record_breakdown \<^unchecked_name>\<open>Phi_Sledgehammer_Solver.normalise\<close> exn;
  case Interrupt_Family.find_interrupt exn of
    SOME interrupt => Exn.reraise interrupt
  | NONE =>
  case exn of
    Auto_Fail _       => Exn.reraise exn                 (*already our vocabulary*)
  | Timeout.TIMEOUT _ => raise Auto_Fail Timeout
  | _ =>
      let val parts = case Par_Exn.dest exn of SOME (l as _::_) => l | _ => [exn]
          val worst =
            case map classify parts of
              [] => Internal_Failure (Runtime.exn_message exn)
            | r :: rs => fold (fn r' => fn acc =>
                                 if reason_rank r' > reason_rank acc then r' else acc) rs r
       in raise Auto_Fail
            (* the payload describes the ORIGINAL exception, container and all *)
            (case worst of Internal_Failure _ => Internal_Failure (Runtime.exn_message exn)
                         | r => r)
      end)

fun head_only tac th =
  if Thm.nprems_of th = 0
  then all_tac th
  else Goal.protect 1 th |> tac |> Seq.map Goal.conclude

fun auto_obligation_solver (ctxt, th) = Seq.make (fn () =>
       Seq.pull (head_only (SOLVED' (fn _ => Clasimp.auto_tac ctxt) 1) th))

fun auto_obligation_solver1 (ctxt, th) = th
       |> head_only (SOLVED' (fn _ => Clasimp.auto_tac ctxt) 1)
       |> Seq.pull
       |> (fn NONE => raise Auto_Fail Application_Fails
            | SOME (th', _) => (ctxt, th'))

(* `""` is NOT a proof text.  It used to mean "originally closed by classical
   automation", and replaying it re-RAN auto -- a search instruction wearing a
   replay's clothes.  With that clause gone, `""` has no producer left, so a
   store hit can never start a proof search.  Stock `""` records need no special
   rule: the parser rejects them, which lands in the catch-all below, which the
   caching layer reads as "cached proof no longer works, search again". *)
(*the replay trace, off by default: one line per replayed method text*)
val trace_replay = Attrib.setup_config_bool \<^binding>\<open>auto_sledgehammer_trace_replay\<close> (K false)

fun eval_prf_str0 kws n limits prf (ctxt,sequent) = \<^try>\<open>
      let val _ = if Config.get ctxt trace_replay
                  then tracing ("[eval_prf_str] replaying: " ^ quote prf) else ()
          val protected = Goal.protect n sequent
          (*the solver limit goes into the method's static context only: the context
            handed back stays the caller's*)
          val method_ctxt = with_solver_limit (#wall limits) ctxt
          (*evaluate_runtime, not evaluate: the latter's closure check runs every
            named method once on a goal-less dummy state, outside the limits*)
          val seq =
            Method.evaluate_runtime (
              Parse.read_embedded ctxt kws (Method.parser 0) (Input.string prf)
                |> fst
                |> Method.check_text ctxt
              ) method_ctxt [] (ctxt, protected)
        in case Thread_CPU.apply limits (Phi_Proof_Store.timing (
                    Position.setmp_thread_data Position.none Seq.pull)) seq
             of (time, SOME (Seq.Result (ctxt', sequent'), _)) =>
                  if Thm.no_prems sequent'
                  then ((time,prf), (ctxt', Goal.conclude sequent'))
                  else raise Auto_Fail Subgoal_unsolved
              | _ => raise Auto_Fail Application_Fails
      end catch Timeout.TIMEOUT _ => raise Auto_Fail Timeout
              | Auto_Fail err => Exn.reraise (Auto_Fail err)
              (*a Par_Exn wrapping an interrupt is an interrupt, not an unknown failure:
                \<^try> lets only a bare interrupt through*)
              | err => if Interrupt_Family.contains_interrupt err then Exn.reraise err
                       else (tracing ("[eval_prf_str] FAILED on " ^ quote prf ^ ": " ^
                                      Runtime.exn_message err);
                             raise Auto_Fail (Unknown (Runtime.exn_message err))) \<close>

(*record point (EVENT_LOG_PLAN 7): a breakdown leaving a replay is attributed
  with its limits and the wall-clock elapsed at that moment; record_breakdown
  is a no-op otherwise.  Behaviour unchanged.*)
fun eval_prf_str kws n (limits as {thread_cpu, wall}) prf cs =
  let val t0 = Time.now ()
   in case Exn.capture_body (fn () => eval_prf_str0 kws n limits prf cs) of
        Exn.Res r => r
      | Exn.Exn exn =>
          (Exception_Log.record_breakdown
             ("eval_prf_str thread_cpu=" ^ Time.toString thread_cpu ^
              " wall=" ^ (case wall of SOME w => Time.toString w | NONE => "none") ^
              " elapsed=" ^ Time.toString (Time.now () - t0) ^
              " prf=" ^ String.substring (prf, 0, Int.min (size prf, 40))) exn;
           Exn.reraise exn)
  end


fun eval_prf_str_stat kws timeout F_None prf stat =
    let val ctxt = Proof.context_of stat
        val limit = Time.fromSeconds timeout
    in \<^try>\<open>
       (case Timeout.apply limit
                (Position.setmp_thread_data Position.none Seq.pull)
                (Proof.apply (Parse.read_embedded ctxt kws Method.parse
                                                  (Input.string ("(" ^ prf ^ ")")))
                             (Proof.map_context (with_solver_limit (SOME limit)) stat))
          of (SOME (Seq.Result stat', _)) =>
               (prf, Proof.map_context (Config.restore SMT_Config.timeout ctxt) stat')
           | _ => case F_None of SOME f => f()
                               | NONE => raise Auto_Fail Application_Fails)
        catch Timeout.TIMEOUT _ => (
          tracing "The proof fails due to timeout. Re-searching proofs...";
          raise Auto_Fail Timeout)
            | Auto_Fail reason => raise Auto_Fail reason
            | err => (
          tracing ("Unexpected error, maybe a bug: " ^ Runtime.exn_message err);
          raise Auto_Fail (Unknown (Runtime.exn_message err))) \<close>
    end


(** Sledgehammer **)

val full_keywords = Thy_Header.get_keywords \<^theory>
val keywords = Keyword.no_major_keywords full_keywords

val hasty_mode = Attrib.setup_config_bool \<^binding>\<open>auto_sledgehammer_hasty\<close> (K false)

local
  fun is_open_paren  t = Token.keyword_with (fn s => s = "(") t
  fun is_close_paren t = Token.keyword_with (fn s => s = ")") t
  fun drop_leading_paren_group (t :: rest) =
        if is_open_paren t
        then let fun skip d (x :: xs) =
                      if is_open_paren  x then skip (d+1) xs
                      else if is_close_paren x then
                           if d <= 1 then xs else skip (d-1) xs
                      else skip d xs
                  | skip _ [] = []
              in skip 1 rest end
        else t :: rest
    | drop_leading_paren_group [] = []
  fun build_variant replace_metis toks1 =
    let val sep = find_index (fn tok => Token.is_command tok andalso
                                        (Token.content_of tok = "apply" orelse
                                         Token.content_of tok = "by")) toks1
        val (using, tac) = if sep = ~1 then raise Fail "internal bug #e12asfwgy44"
                           else (take sep toks1, drop (sep+1) toks1)
        val (lead_open, body) =
              case tac of
                (t :: rest) => if is_open_paren t then ([t], rest) else ([], tac)
              | [] => ([], tac)
        val (is_metis, body') =
              case body of
                (t :: rest) =>
                  if Token.content_of t = "metis" andalso not (Token.is_command t)
                  then (true, drop_leading_paren_group rest)
                  else (false, body)
              | [] => (false, body)
        fun unparse toks = String.concatWith " " (map Token.unparse toks)
        fun unparse_tac (tok1::tok2::R) =
              if Token.keyword_with (fn s => s = "[") tok2
                 andalso not (Token.keyword_with (K true) tok1)
              then "(" ^ unparse [tok1] ^ ")" ^ unparse (tok2::R)
              else unparse (tok1::tok2::R)
          | unparse_tac toks = unparse toks
        val rhs =
              if is_metis andalso replace_metis
              then unparse lead_open ^ "smt (cvc5) " ^ unparse body'
              else unparse_tac tac
     in (is_metis,
         (if null using then "" else "(insert " ^ unparse using ^ ")[1], ") ^ rhs)
    end
in
fun mk_proof_candidates s_prf =
  let val tokens = Input.string s_prf
                      |> Input.source_explode
                      |> Token.tokenize full_keywords {strict = true}
                      |> filter Token.is_proper
      val toks1 = case tokens of
                    [] => raise Fail "internal bug #e12asfwgy43"
                  | (tok::L) =>
                      if Token.is_command tok andalso Token.content_of tok = "using"
                      then L else tok::L
      val (is_metis, prf) = build_variant false toks1
      val smt_prf_opt =
            if is_metis then SOME (#2 (build_variant true toks1)) else NONE
   in {is_metis = is_metis, metis_prf = prf, smt_prf_opt = smt_prf_opt}
  end
end

(*Proof texts are stored with their own scope.  `[n]` is the real Isar combinator
  Select_Goals, so the record says for itself which goals it speaks for instead
  of depending on the reader to arrange the state.  It only attaches to a bare
  method name or a PARENTHESISED group -- `auto [1]` parses as an argument to
  auto -- hence the parentheses.*)
fun scoped prf = "(" ^ prf ^ ")[1]"

fun sledgehammer_leading_subgoal timeout_opt override hasty stat0 =
  let val N = #goal (Proof.goal stat0) |> Thm.nprems_of
      val _ = if N = 0 then error "No subgoal!" else ()
      (*every other subgoal is hidden in the protected conclusion*)
      val stat = Proof.refine_primitive (K (Goal.protect 1)) stat0
      val shortcut = Single_Assignment.var \<^unchecked_name>\<open>\<phi>sledgehammer.shortcut\<close>
      val futures = Synchronized.var \<^unchecked_name>\<open>\<phi>sledgehammer.futures\<close> []
      val found_proof = Synchronized.var \<^unchecked_name>\<open>\<phi>sledgehammer.found_proof\<close> false
      val sledgehammer_params = get_sledgehammer_params (Proof.context_of stat)
      val ctxt = Proof.context_of stat
      val pptimeout = Config.get ctxt preplay_timeout
      val try_cvc5 = Config.get ctxt SMT_Config.oracle
      val group = Future.new_group (Future.worker_group ())
      val effective_timeout = case timeout_opt of
            SOME t => SOME t
          | NONE => (case AList.lookup (op =) sledgehammer_params "timeout" of
              SOME s => Option.mapPartial (fn secs =>
                  if secs <= 0 then NONE else SOME (Time.fromSeconds secs))
                (Int.fromString s)
            | NONE => let val secs = Options.default_int \<^system_option>\<open>sledgehammer_timeout\<close>
                       in if secs <= 0 then NONE else SOME (Time.fromSeconds secs) end)
      val deadline = Option.map (fn t => Time.scale 0.8 t) effective_timeout

      (*a candidate counts only if its scoped text closes the subgoal: Goal.finish raises
        otherwise*)
      fun replay timeout prf =
        let val text = scoped prf
            val (_, stat') = eval_prf_str_stat keywords timeout NONE text stat
         in (text, Proof.refine_primitive Goal.finish stat') end
      (*the one place where a result is taken; the other tasks are cancelled*)
      fun take result =
        ((Single_Assignment.assign shortcut result handle Fail _ => ())
       ; Future.cancel_group group)

      fun dirty_hack s =
        if String.isSubstring "found a falsification" s
        then Future.cancel_group group
        else if hasty
        then if String.isSubstring "found a proof" s
          then take ("<cheat>",
                     Proof.refine (Method.Basic (fn ctxt =>
                         Method.METHOD (fn _ => Skip_Proof.cheat_tac ctxt 1))) stat
                     |> Seq.the_result "cheat fails?!"
                     |> Proof.refine_primitive Goal.finish)
          else ()
        else
        let val _ = if String.isSubstring "found a proof" s
                    then Synchronized.change found_proof (K true) else ()
            fun tree_text (XML.Elem (_, ts)) = String.concat (map tree_text ts)
              | tree_text (XML.Text t) = t
            fun find_sendback (XML.Elem ((name, _), ts)) =
                  if name = Markup.sendbackN then SOME (String.concat (map tree_text ts))
                  else get_first find_sendback ts
              | find_sendback (XML.Text _) = NONE
         (* The proof command is the text of the `sendback` markup element
            (Active.sendback_markup_command); its facts may come first as
            `using ...`, which mk_proof_candidates turns into `insert`.
            Non-suggestion messages ("... found a proof ...", "Duplicate proof")
            carry no sendback element and are just logged. *)
         in case get_first find_sendback (YXML.parse_body s)
            of NONE => tracing s
             | SOME s_prf => let
              (* preplay time suffix "(NN ms)"/"(NN s)": a "(" followed by a digit.
                 Proof-command parens ("(metis ...", "(smt ...") are followed by a
                 letter, so this reliably detects a successful preplay. *)
              val preplay_succeeded = is_some (CharVector.findi (fn (i, c) =>
                    c = #"(" andalso i + 1 < size s andalso Char.isDigit (String.sub (s, i + 1))) s)
              val {is_metis = _, metis_prf = prf, smt_prf_opt = raw_smt_opt} =
                    mk_proof_candidates s_prf
              val smt_prf_opt = if try_cvc5 then raw_smt_opt else NONE
              val _ = tracing s
              fun eval_future () =
                let val candidates = prf :: (case smt_prf_opt of SOME s => [s] | NONE => [])
                    val new_futures = Future.forks {name="SH-preplay", group = SOME group, deps = [], pri=50, interrupts=true}
                      (map (fn p => fn () =>
                        case try (Future.interruptible_task (replay pptimeout)) p
                          of SOME r => take r
                           | NONE => ()) candidates)
                 in Synchronized.change futures (fn L => new_futures @ L)
                end
              in if preplay_succeeded
               then case try (replay 3) prf
                   of SOME r => take r
                    | NONE => eval_future ()
               else eval_future ()
             end
        end

      val watchdog = Option.map (fn dl =>
            Event_Timer.request {physical = true} (Time.now () + dl) (fn () =>
              if not (Synchronized.value found_proof)
              then (tracing "no proof found. give up in advance"; Future.cancel_group group)
              else ()))
          deadline

      val results =
        Future.forks {name="\<phi>SH", group = SOME group, deps = [], pri=10, interrupts=true} [(fn () =>
        (*capture site (EVENT_LOG_PLAN 7): the sledgehammer arm runs on a
          worker; the region is bounded by the hammer timeout*)
        Exception_Log.capture
          {site = "hammer sledgehammer", record = Exception_Log.default_record}
          (fn () =>
            ( Sledgehammer.run_sledgehammer
                (Sledgehammer_Commands.default_params (Proof.theory_of stat) sledgehammer_params)
                    Sledgehammer_Prover.Normal
                    (SOME dirty_hack) 1 override
                    (silence_state stat |> Proof.map_context (with_solver_limit effective_timeout))
            ; ())))]
        |> Future.join_results
   in Future.join_results (Synchronized.value futures)
     ; (case watchdog of SOME req => ignore (Event_Timer.cancel req) | NONE => ())
     ; Future.cancel_group group
       (*a bug must not be hidden: after the cleanup, a failure of the sledgehammer arm is
         raised unless it is an interrupt (a proof was found, or the watchdog fired)*)
     ; List.app (fn Exn.Exn exn =>
                      if Interrupt_Family.contains_interrupt exn then () else Exn.reraise exn
                  | Exn.Res () => ()) results
     ; Single_Assignment.peek shortcut
  end

(*** Proof search using Sledgehammer ***)

datatype goal_scope = Leading | Each_Goal | All_At_Once

local

(* One of TWO kernel constraints guarding the fork (the other, proof terms, is
   tested at the forking decision below): the proposition promised to
   Goal.future_result must be free of schematic variables or the kernel refuses
   it outright.

   Term.maxidx_term, NEVER Thm.maxidx_of_cterm: Thm.cprem_of copies the WHOLE
   sequent's maxidx into each premise's cterm, and in this system the protected
   conclusion almost always carries schematics -- judging by the cterm's maxidx
   would misfire on every goal and switch asynchrony off permanently.

   Nothing object-logic-specific belongs here.  This combinator lives in the
   HOL-and-below layer and is used by callers that know nothing of each other. *)
fun is_schematic t = Term.maxidx_term t ~1 <> ~1

(* Everything crossing the promise boundary is beta-normalised with THIS pair:
   Envir.beta_norm to build a shape, Thm.beta_conversion true to bridge a
   theorem back to the un-normalised one.  They are the same normalisation
   (Pure/thm.ML), which is what makes the bridges below exact.  The reason is
   Goal.protect / Goal.conclude: both are compositions whose full-normalisation
   branch beta-normalises what they substitute or strip back, so a promise
   built from un-normalised terms would not match what is delivered. *)
fun beta_norm_cterm ctxt ct = Thm.cterm_of ctxt (Envir.beta_norm (Thm.term_of ct))

(* Fork the proof of `goal`, starting the solver from `goal_state`.  Returns the
   by-product future and the theorem of `goal` that the promise stands for.
   Only ONE fork happens: the ('a * thm) future is split with Future.map, which
   builds dependent tasks rather than running the proof a second time. *)
fun fork_state {failure_msg, user_facing} ctxt f (goal : cterm, goal_state : thm) =
  let
    (*Computed ONCE: it is both the input of the exec-id test below and the
      argument handed to Execution.fork, and the two must not disagree.*)
    val pos = Position.make (Thread_Position.get ())
    val compose = the_default (default_failure_msg ctxt goal_state) failure_msg
    val hyps = Assumption.all_assms_of ctxt
    (*The promise is shaped like what Goal.conclude DELIVERS, not like what the
      context holds: conclude strips the hyps back through its
      full-normalisation branch, so one carrying a beta-redex would arrive
      normalised and the aconv assertion below would fire on a proof that
      actually succeeded.  The RAW hyps stay in use for implies_intr and assume
      -- they must match the assumptions the theorem really carries, or the
      hypothesis is left dangling -- and the discharge below bridges. *)
    val promise = Drule.list_implies (map (beta_norm_cterm ctxt) hyps, goal)
    fun body () =
      let
        val (a, st) = f (ctxt, goal_state)
        (* Goal.conclude does NOT check that the state is finished; skipping this
           turns an unsolved subgoal into a `bad prop` at fulfilment time, far
           from the cause. *)
        val th = Goal.check_finished ctxt st
              |> fold_rev Thm.implies_intr hyps
              |> Goal.conclude
        val _ =
          if Thm.prop_of th aconv Thm.term_of promise then ()
          else raise THM ("async_prove: the solver returned a conclusion that is \
                          \not the one it was given", 0, [th])
      in (a, th) end
    (*Which fork to use.  Execution.fork is what keeps a PIDE command displayed
      as running -- it ends with `status (Future.task_of future) [Markup.forked]`,
      the same thing Isabelle's own forked proofs rely on (Pure/goal.ML) -- and
      it reports a failure by itself.  It needs an exec id in the position:
      without one the id defaults to 0, a pre-registered slot that is never
      purged, where the group leaks and every error is SILENCED (execution.ML:
      `if exec_id = 0 then ()`).

      The MISSING-id case does not arrive here at all -- async_prove sends a
      user_facing request with no exec id to synchronous execution instead, so
      that "it returned" keeps meaning "it is done".  What is left for this test
      is the STALE id: a command already purged by a document edit.  There we do
      fork, plainly -- the command is gone from the document, so there is no
      running status to show anyway, and running a full search (an AoA call can
      take a minute) in its thread would work for nobody.

      `try` guards parse_id, which raises Fail on a non-numeric id (put_id accepts
      any string).  is_running_exec cannot be the whole test on its own: slot 0 is
      pre-registered, so it answers true for a position with no id at all.

      is_running_exec and the fork below race: the entry can be purged in between,
      and Execution.fork then raises Fail.  Catching it is safe -- the table
      update that raises happens BEFORE anything is forked, so nothing runs twice.*)
    val live_exec_id =
      if not user_facing then NONE   (*a plain fork is what this mode asked for*)
      else (case Option.join (try Position.parse_id pos) of
              SOME i => if Execution.is_running_exec i then SOME i else NONE
            | NONE => NONE)
    (*The shape conversion sits at the OUTERMOST point of the body, where the
      exception is still in its original form: failure_msg pattern-matches on the
      solver's own constructors (Auto_Fail, Agent_Give_Up, ...) and any later
      wrapping -- Runtime.CONTEXT from Execution.fork, Par_Exn from a join --
      would defeat it.  Everything is caught, only interrupts pass through: the
      body can also escape with a bare ERROR, a THM, or Agent_Give_Up.
      `report_here` is passed in rather than derived from user_facing, because
      the deciding fact is whether THIS fork actually went through Execution
      (which reports by itself) -- and the Fail fallback below flips that after
      the test above has already run.*)
    fun forked_body report_here () =
      case Exn.capture_body body of
        Exn.Res r => r
      | Exn.Exn exn =>
          if Exn.is_interrupt exn then Exn.reraise exn
          else
            let
              val msg = compose exn
              val _ = if report_here
                      then Future.error_message pos ((serial (), msg), NONE)
                      else ()
            in
              if user_facing then raise ERROR (msg ^ Position.here pos)
              else Exn.reraise exn
            end
    fun plain_fork () = (singleton o Future.forks)
          {name = "\<phi>System-async-proof", group = NONE, deps = [], pri = ~1,
           interrupts = true} (forked_body true)
    val future =
      (case live_exec_id of
         NONE => plain_fork ()
       | SOME _ =>
           Execution.fork {name = "\<phi>System-async-proof", pos = pos, pri = ~1}
                          (forked_body false)
           handle Fail _ => plain_fork ())
    val _ = Phi_Proof_Store.register_async_task (Future.task_of future)
              (Proof_Context.theory_of ctxt)
    (*The promise branch.  user_facing already got its ERROR composed inside the
      body, so this only has to pass it on -- but through a dependent fork rather
      than Future.map, because join_result does not wrap it in Par_Exn and the
      text stays clean for the batch join at theory finish.  Not user_facing
      keeps Auto_Fail verbatim, exactly like the by-product branch below.*)
    val thm_future =
      if not user_facing then Future.map snd future
      else
        (singleton o Future.forks)
          {name = "\<phi>System-async-proof-promise", group = NONE,
           deps = [Future.task_of future], pri = ~1, interrupts = true}
          (fn () =>
             case Future.join_result future of
               Exn.Res (_, th) => th
             | Exn.Exn exn => Exn.reraise exn)
    val proved =
      Goal.future_result ctxt thm_future (Thm.term_of promise)
        (*`a ⊢ beta_norm a` discharges the normalised premise while recording
          the RAW assumption, which is what Assumption.export later expects.*)
        |> fold (fn a => fn th =>
              Thm.implies_elim th
                (Thm.equal_elim (Thm.beta_conversion true a) (Thm.assume a))) hyps
  in (Future.map fst future, proved) end

(* What the solver was supposed to have consumed.  Leading can only assert "one
   fewer premise" -- it attacks the major premise by definition and several of
   its call sites run on states with more subgoals than that. *)
fun check_exit scope nprems (forked, futs, sequent') =
 (case scope of
    Leading =>
      if Thm.nprems_of sequent' = nprems - 1 then ()
      else raise THM ("async_prove/Leading: the solver did not consume exactly \
                      \one subgoal", 0, [sequent'])
  | _ =>
      if Thm.no_prems sequent' then ()
      else raise THM ("async_prove: subgoals were left unsolved", 0, [sequent']);
  (forked, futs, sequent'))

in

fun async_prove mode scope f (ctxt, sequent) =
  (* Zero subgoals short-circuit, for all three scopes at once: Leading's exit
     assertion would demand -1 premises; All_At_Once's promise
     Conjunction.intr_balanced [] quietly degenerates to asm_rl while the inverse
     Conjunction.elim_balanced 0 raises List.Empty. *)
  if Thm.no_prems sequent then (false, [], sequent)
  else
  let
    val nprems = Thm.nprems_of sequent
    val cprems = map (Thm.cprem_of sequent) (1 upto nprems)
    val targets = case scope of Leading => [hd cprems] | _ => cprems
    val async = (case mode of Sync => false | Async _ => true)
    val assms_ok = not (exists (is_schematic o Thm.term_of) (Assumption.all_assms_of ctxt))
    val bad = find_index (is_schematic o Thm.term_of) targets
    (*Thm.future refuses promises while proof terms are recorded.  Test at the
      decision point: inside fork_state the fork would already be running.*)
    val proofs_ok = not (Proofterm.any_proofs_enabled ())
    (*A user_facing request wants Execution.fork, and that needs an exec id in the
      position.  Without one -- Isa-REPL builds its positions with id = "" -- the
      fork would land in the pre-registered slot 0, where the group leaks and
      every error is silenced.  Forking anyway with a plain Future.forks would
      bring back exactly the disease this mode exists to cure: the call returns
      while the proof is still running, so "it passed" means nothing.  So run
      synchronously instead: slower, but the failure is visible on the spot.
      A STALE id is a different case -- there the command is gone from the
      document, and fork_state still forks, plainly.*)
    val exec_id_ok =
      (case mode of
         Async {user_facing = true, ...} =>
           is_some (Position.id_of (Position.make (Thread_Position.get ())))
       | _ => true)
    val forking = async andalso assms_ok andalso bad < 0 andalso proofs_ok
                  andalso exec_id_ok
    val _ =
      if async andalso not forking
      then tracing ("[async_prove] running synchronously instead: " ^
                   (if not assms_ok
                    then "a context assumption contains a schematic variable"
                    else if bad >= 0
                    then "subgoal " ^ string_of_int (bad + 1) ^
                         " contains a schematic variable"
                    else if not proofs_ok
                    then "proof term recording is enabled, and the kernel \
                         \refuses promised theorems (Thm.future)"
                    else "this position carries no exec id, so the fork could not \
                         \be the one that keeps the command displayed as running"))
      else ()
  in
    check_exit scope nprems (
    if not forking
    then
      (*Degrading to synchronous execution keeps the SHAPE the mode asked for:
        an Async {user_facing = true} request still fails as an error message,
        an Async {user_facing = false} one still fails with a raw Auto_Fail, and
        Sync always does.  What the caller does see differently is WHEN: the
        exception arrives at this call instead of at a join.*)
      let
        fun shape body =
          (case mode of
             Async {failure_msg, user_facing = true} =>
               let val pos = Position.make (Thread_Position.get ())
                   val compose = the_default (default_failure_msg ctxt sequent) failure_msg
                in
                 case Exn.capture_body body of
                   Exn.Res r => r
                 | Exn.Exn exn =>
                     if Exn.is_interrupt exn then Exn.reraise exn
                     else raise ERROR (compose exn ^ Position.here pos)
               end
           | _ => body ())
      in
        shape (fn () =>
          case scope of
             (* the loop that used to live in all_auto: one premise per call *)
             Each_Goal =>
               let fun loop sequent acc =
                     if Thm.no_prems sequent then (rev acc, sequent)
                     else let val (a, sequent') = f (ctxt, sequent)
                           in loop sequent' (a :: acc) end
                   val (as_, sequent') = loop sequent []
                in (false, map Future.value as_, sequent') end
           | _ =>
               let val (a, sequent') = f (ctxt, sequent)
                in (false, [Future.value a], sequent') end)
      end
    else
      let
        (*Unreachable: `forking` implies `async`, which is exactly `mode = Async`.*)
        val payload = (case mode of Async r => r
                        | Sync => raise Fail "async_prove: forking without Async")
      in
      (case scope of
         All_At_Once =>
           let
             (* Promise G_1 &&& ... &&& G_n and NEVER the conclusion: in this
                system the conclusion almost always carries schematics, which the
                kernel rejects when the promise is generalised.

                Both sides are BETA-normalised, symmetrically.  Normalising
                only the extracted G_i would break Thm.implies_elim, whose
                match is alpha-only.

                This is NOT merely compensating for what the AoA round trip
                does to the conclusion (that cause is fixed at its own end by
                the boundary restore, stage 4e).  Goal.protect below is a
                composition, and Thm.bicompose's full-normalisation branch
                beta-normalises the term it substitutes: promising the RAW
                cprems while the solver receives a beta-normalised state makes
                fork_state's aconv assertion fire on a SUCCESSFUL proof
                whenever a subgoal carries a beta-redex.  Normalising both
                sides up front keeps the promise and the state in one shape
                (stage 4d retired and restored, round-6 review).

                BETA only, no eta: measured, Goal.protect leaves eta-redexes
                untouched, so eta buys nothing here and costs R30 — with eta
                the agent would see eta-contracted subgoals inside the fork
                body, which enter its prompts and pattern matching. *)
             val norm = map (beta_norm_cterm ctxt) cprems
             val conj = Conjunction.mk_conjunction_balanced norm
             (* G_1 ==> ... ==> G_n ==> #(G_1 &&& ... &&& G_n); same shape as
                Minilang's merge_goal_states, which runs this in production *)
             val goal_state =
                   Conjunction.intr_balanced (map Thm.assume norm)
                     |> Goal.protect 0
                     |> fold_rev Thm.implies_intr norm
             val (fut, proved) = fork_state payload ctxt f (conj, goal_state)
             val parts = Conjunction.elim_balanced nprems proved
             val sequent' =
                   fold2 (fn cprem => fn part => fn seq =>
                            Thm.implies_elim seq
                              (Thm.equal_elim
                                 (Thm.symmetric (Thm.beta_conversion true cprem)) part))
                         cprems parts sequent
            in (true, [fut], sequent') end
       | _ =>
           (*Same shape as All_At_Once above, for the same reason: Goal.init's
             protection is stripped by a Goal.conclude that beta-normalises, so
             promise and state are built from the normalised cprem and the
             bridge puts the raw one back for implies_elim.*)
           let val (futs, sequent') =
                 fold (fn cprem => fn (acc, seq) =>
                        let val ncprem = beta_norm_cterm ctxt cprem
                            val (fut, th) =
                              fork_state payload ctxt f (ncprem, Goal.init ncprem)
                         in (fut :: acc,
                             Thm.implies_elim seq
                               (Thm.equal_elim
                                  (Thm.symmetric (Thm.beta_conversion true cprem)) th))
                        end)
                      targets ([], sequent)
            in (true, rev futs, sequent') end)
      end)
  end

end

(*the named facts of ctxt, without "this"; with local_only, only those that are not
  facts of the context outside the proof*)
fun named_facts_of local_only ctxt =
  Facts.dest_static false
    (if local_only then [Proof_Context.facts_of (Phi_Help.outer_context ctxt)] else [])
    (Proof_Context.facts_of ctxt)
  |> filter_out (fn (name, _) => name = \<^unchecked_name>\<open>local.this\<close>)

fun find_local_may_false ctxt =
  named_facts_of true ctxt
  |> get_first (fn (name0, ths) =>
       get_first (fn th =>
         let val th' = Thm.transfer' ctxt th
         in if may_entail_false (Thm.prop_of th')
            then SOME (Facts.extern ctxt (Proof_Context.facts_of ctxt) name0, th')
            else NONE
         end) ths)

(* Carries the search unit's (time, proof text) pair through, prefixing the
   text where it had to insert a locally-false fact first. *)
fun wrapper f (ctxt,sequent) =
  if Thm.no_prems sequent
  (* "-" says "nothing to do, nothing to replay"; it is not a placeholder. *)
  then ((Phi_Proof_Store.zero_times, "-"), sequent)
  else case Thm.major_prem_of sequent
    of Const (\<^const_name>\<open>Trueprop\<close>, _) $ \<^const>\<open>True\<close> =>
            ((Phi_Proof_Store.zero_times, "rule TrueI"), @{thm TrueI} RS sequent)
     | _ => if getenv "DEBUG_DISABLE_SH" = "yes"
            then error "Proof fails and Sledgehammer is disable due to debugging"
            else
              let val (sequent', insert_prefix) =
                    case find_local_may_false ctxt of
                      SOME (name, th) =>
                        (case Seq.pull (Method.insert_tac ctxt [th] 1 sequent) of
                           SOME (s', _) =>
                             (s', "insert " ^ Phi_Help.quote_fact name ^ ", ")
                         | NONE => (sequent, ""))
                    | NONE => (sequent, "")
                  val ((time, prf), result) = f (ctxt, sequent')
              in ((time, insert_prefix ^ prf), result) end


fun funpow' (0: int) _ x = x
  | funpow' n f x = funpow' (n - 1) f (f n x)

fun trim_makrup msg =
  let fun auto _ [] = []
        | auto acc (#"\005" :: L) = auto (not acc) L
        | auto true (#"\127" :: L) = auto true L
        | auto true (x :: L) = x :: auto true L
        | auto false (_ :: L) = auto false L
   in String.implode (auto true (String.explode msg))
  end


fun restore_interval (Facts.FromTo (i,j)) = string_of_int i ^ "-" ^ string_of_int j
  | restore_interval (Facts.From i) = string_of_int i ^ "-"
  | restore_interval (Facts.Single i) = string_of_int i
fun restore_ref (Facts.Named ((name,_), NONE)) = Phi_Help.quote_fact name
  | restore_ref (Facts.Named ((name,_), SOME ivs)) =
      Phi_Help.quote_fact name ^ "(" ^ String.concatWith "," (map restore_interval ivs) ^ ")"
  | restore_ref (Facts.Fact expr) = "\<open>" ^ trim_makrup expr ^ "\<close>"
fun restore_ref' (rf, []) = restore_ref rf
  | restore_ref' (rf, attrs) =
      restore_ref rf ^ "[" ^
          space_implode "," (map (fn attr => space_implode " " (map Token.unparse attr)) attrs)
        ^ "]"

val iv_ord = int_ord o apply2 (fn Facts.FromTo (i,_) => i
                                | Facts.From i => i
                                | Facts.Single i => i)
local open Facts
fun collapse_iv' (From i :: _) = [From i]
  | collapse_iv' ((X as FromTo (i,j)) :: (LL as FromTo(k,l) :: L)) =
      if k <= j     then collapse_iv' (FromTo (i,l) :: L)
      else if j+1=k then collapse_iv' (FromTo (i,l) :: L)
                    else X :: collapse_iv' LL
  | collapse_iv' ((X as FromTo (i,j)) :: (LL as Single k :: L)) =
      if k <= j     then collapse_iv' (FromTo (i,j) :: L)
      else if j+1=k then collapse_iv' (FromTo (i,k) :: L)
                    else X :: collapse_iv' LL
  | collapse_iv' ((X as Single i) :: (LL as FromTo(k,l) :: L)) =
      if k <= i     then collapse_iv' (FromTo (k,l) :: L)
      else if i+1=k then collapse_iv' (FromTo (i,l) :: L)
                    else X :: collapse_iv' LL
  | collapse_iv' ((X as Single i) :: (LL as Single k :: L)) =
      if k = i      then collapse_iv' (Single k :: L)
      else if i+1=k then collapse_iv' (FromTo (i,k) :: L)
                    else X :: collapse_iv' LL
  | collapse_iv' L = L
fun collapse_iv L = collapse_iv' (sort iv_ord L)
fun merge_iv (SOME a) (SOME b) = SOME (a @ b)
  | merge_iv NONE (SOME x) = SOME x
  | merge_iv (SOME x) NONE = SOME x
  | merge_iv NONE NONE = NONE
fun merge_facts' ((x1 as (Named ((s1,p1),iv1), att1)) :: (L2 as (Named ((s2,p2),iv2), att2) :: L))
      = if s1 = s2 andalso pointer_eq (att1, att2)
        then merge_facts' ((Named ((s1,p1), merge_iv iv1 iv2), att1) :: L)
        else x1 :: merge_facts' L2
  | merge_facts' L = L
in
val collapse_iv = collapse_iv
fun fact_ord (Named ((s1,_),iv1), Named ((s2,_),iv2)) =
      prod_ord string_ord (option_ord (list_ord iv_ord)) ((s1,iv1), (s2,iv2))
  | fact_ord (Named _, Fact _) = GREATER
  | fact_ord (Fact _, Named _) = LESS
  | fact_ord (Fact s1, Fact s2) = string_ord (s1, s2)

fun merge_facts ctxt facts =
         facts
      |> sort (fact_ord o apply2 fst)
      |> merge_facts'
      |> map (apfst (fn Named (name, SOME iv) =>
                          let val iv' = collapse_iv iv
                                     |> (fn X as [FromTo (1,n)] =>
                                           (( if n = length (Proof_Context.get_thms ctxt (fst name))
                                              then NONE
                                              else SOME X )
                                              handle ERROR _ => SOME X )
                                          | X => SOME X)
                           in Named (name, iv')
                          end
                      | X => X))
end


(** MePo-guided fastforce **)

fun facts_as_mepo_lazy_facts local_only ctxt =
  let
    val transfer = Thm.transfer' ctxt
    val local_facts = Proof_Context.facts_of ctxt
    val named_locals = named_facts_of local_only ctxt
  in
    maps (fn (name0, ths) =>
      let val n = length ths
          val extern_name = Facts.extern ctxt local_facts name0
          val quoted_name = Phi_Help.quote_fact extern_name
      in map_index (fn (j, th0) =>
        let
          val th = transfer th0
          val get_name = fn () =>
            if name0 = "" then Sledgehammer_Fact.cartouche_thm ctxt th
            else if n > 1 then quoted_name ^ "(" ^ string_of_int (j + 1) ^ ")"
            else quoted_name
          val stature = (ATP_Problem_Generate.Local, ATP_Problem_Generate.General)
        in ((get_name, stature), th) : Sledgehammer_Fact.lazy_fact
        end
      ) ths
      (*a hidden fact has no name that a method text could refer to*)
      |> (name0 <> "" andalso Long_Name.is_hidden extern_name) ? K []
      end
    ) named_locals
    |> filter_out (fn (_, th) => is_of_class_thm th)  (* drop OFCLASS lemmas *)
  end

local

val mepo_dummy_params = {
  debug = false, verbose = false, overlord = false, spy = false,
  provers = [], abduce = NONE, falsify = NONE, type_enc = NONE,
  strict = false, lam_trans = NONE, uncurried_aliases = NONE,
  learn = false, fact_filter = NONE, induction_rules = NONE,
  max_facts = NONE, fact_thresholds = (0.45, 0.85),
  max_mono_iters = NONE, max_new_mono_instances = NONE,
  max_proofs = 1, isar_proofs = NONE, compress = NONE,
  try0 = false, smt_proofs = false, instantiate = NONE, minimize = false,
  slices = 1, timeout = Time.fromSeconds 5,
  preplay_timeout = Time.fromSeconds 1, expect = "", cache_dir = NONE
} : Sledgehammer_Prover.params

(* The clause of fastforce that adds (add = true) or deletes a fact of this kind,
   with the attribute that the clause applies (clasimp_modifiers).  A fact of
   unknown kind is added as a simp rule, and so deleted as one *)
fun clause_of true T_SIMP = ("simp", Simplifier.simp_add)
  | clause_of true T_UNKNOWN = ("simp", Simplifier.simp_add)
  | clause_of true T_INTRO = ("intro", Classical.unsafe_intro NONE)
  | clause_of true T_ELIM = ("elim", Classical.unsafe_elim NONE)
  | clause_of true T_DEST = ("dest", Classical.unsafe_dest NONE)
  | clause_of true T_CONG = ("cong", Simplifier.cong_add)
  | clause_of true T_SPLIT = ("split", Simplifier.attrib Splitter.add_split)
  | clause_of true T_IFF = ("iff", Clasimp.iff_add)
  | clause_of false T_SIMP = ("simp del", Simplifier.simp_del)
  | clause_of false T_UNKNOWN = ("simp del", Simplifier.simp_del)
  | clause_of false T_CONG = ("cong del", Simplifier.cong_del)
  | clause_of false T_SPLIT = ("split del", Simplifier.attrib Splitter.del_split)
  | clause_of false T_IFF = ("iff del", Clasimp.iff_del)
  | clause_of false _ = ("del", Classical.rule_del)

fun fact_clause add (name, th) = clause_of add (infer_type_of_rule name th)

(* Render the cached Isar method string from MePo's selection.
   to_insert / to_add are (name_string, thm) pairs. The name strings produced
   by `facts_as_mepo_lazy_facts`'s `get_name ()` are already valid Isar
   fact references in all three shapes it can produce:
     - "name"           — singleton bundle, quoted where it needs quotes
     - "name(N)"        — j-th member of an N-member bundle (valid Isar selector)
     - "\<open>...\<close>" — cartouche-by-content for anonymous facts
   and the cartouche content is pre-stripped of YXML markup by
   `hackish_string_of_term` inside `Sledgehammer_Fact.cartouche_thm`. So we
   can splice the name strings directly into the generated method text.
   The looping rules are once-firing simprocs for fastforce, by the method
   once_simprocs around it. *)
fun render_fast_mepo_proof to_insert to_add del_pairs looping =
  let
    val ithm = if null to_insert then ""
               else "insert " ^ space_implode " " (map fst to_insert) ^ ", "
    fun once m = if null looping then m
                 else "Auto_Sledgehammer.once_simprocs " ^ space_implode " " (map fst looping) ^
                      " in " ^ cartouche m
    fun clauses add pairs =
      AList.group (op =) (map (fn pair => (#1 (fact_clause add pair), #1 pair)) pairs)
      |> map (fn (label, names) => " " ^ label ^ ": " ^ space_implode " " names)
      |> implode
  in
    "(" ^ ithm ^ once ("fastforce del: disjCI insertCI intro: disjCI insertCI" ^
      clauses true to_add ^ clauses false del_pairs) ^ ")"
  end

in

(* Evaluate a method text of fast_mepo on the i-th subgoal of st, the others kept:
   its times and the state.  The text acts on subgoal 1 of whatever sequent it
   sees, so for i > 1 it gets subgoal i alone (Goal.restrict / unrestrict). *)
fun eval_mepo_proof kws limits i prf (ctxt, st) =
  if i = 1 then eval_prf_str kws 1 limits prf (ctxt, st)
  else
    let val (times, (ctxt', st')) = eval_prf_str kws 1 limits prf (ctxt, Goal.restrict i 1 st)
    in (times, (ctxt', Goal.unrestrict i st')) end

(* Run MePo + fastforce on the i-th subgoal. The run is the rendered text itself,
   evaluated as a replay evaluates it, so a replay does what the run did. On success
   returns the proved sequent, the text, and the times of evaluating it, as a replay
   measures them (NOT including MePo selection, which a replay does not re-run). The
   times are measured with the table of the concept cache of the call where there is
   one, which may already hold what the other branches found. On failure raises
   Auto_Fail.
   lazy_facts: pool for MePo selection; may be empty, and MePo still runs (fact triggers may add facts).
   extra_pairs: user-provided (name, thm) pairs always included.
   del_pairs: user-provided del facts; MePo's suggestions among them are dropped. *)
fun run_mepo_and_render timeout max_facts lazy_facts extra_pairs del_pairs ctxt i st =
  let
    val mepo_pairs =
      let
        (*As in Sledgehammer: triggers need the types of the subgoal's parameters.*)
        val (_, hyp_ts, concl_t) = ATP_Util.strip_subgoal st i ctxt
        val selected = Sledgehammer_MePo.mepo_suggested_facts
                         ctxt mepo_dummy_params max_facts NONE hyp_ts concl_t lazy_facts
        val selected = if null selected
                       then map Sledgehammer_Fact.fact_of_lazy_fact lazy_facts
                       else selected
      in map (fn ((name, _), th) => (name, th)) selected end

    fun among pairs th = exists (fn (_, th') => Thm.eq_thm_prop (th, th')) pairs
    val all_pairs =
      filter_out (fn (_, th) => among extra_pairs th orelse among del_pairs th) mepo_pairs @
      extra_pairs

    val {safe = safe_pairs, looping = looping_pairs} =
      Looping_Simp.split_looping_simps
        {only_check_local = false, ignore_cond = false, local_ignore_cond = false,
         schematize_local_frees = false}
        ctxt all_pairs
    val sbi = should_be_inserted ctxt
    val (to_insert, to_add) =
      fold_rev (fn (name, th) => fn (ins, add) =>
        if sbi (Thm.prop_of th)
        then ((name, th) :: ins, add)
        else (ins, (name, th) :: add)
      ) safe_pairs ([], [])

    (* A fact whose clause cannot apply its attribute is left out of the text, not
       fatal: an attribute raises THM (e.g. Simpdata.mk_eq's RS Eq_TrueI on an
       OFCLASS conclusion), TERM, SIMPLIFIER (a cong rule whose head is a variable)
       or ERROR (an ill-formed intro rule), and one unusable fact must not take the
       whole fastforce branch down. *)
    val quiet = Context.Proof (Context_Position.set_visible false ctxt)
    fun usable add =
      filter (fn pair => can (Thm.apply_attribute (#2 (fact_clause add pair)) (#2 pair)) quiet)

    val prf = render_fast_mepo_proof to_insert (usable true to_add) (usable false del_pairs)
                looping_pairs
    val kws = Keyword.no_major_keywords (Thy_Header.get_keywords (Proof_Context.theory_of ctxt))
    val ((time, _), (_, st')) =
      eval_mepo_proof kws {thread_cpu = Time.zeroTime, wall = SOME timeout} i prf (ctxt, st)
  in (st', prf, time) end

(* Replay a cached Isar method on the i-th subgoal of `st`. *)
fun replay_mepo_proof kws limits i prf cs = #2 (eval_mepo_proof kws limits i prf cs)

fun fast_mepo_tac_in timeout ctxt i st =
  if Thm.nprems_of st < i then Seq.empty
  else
    let val max_facts = Config.get ctxt fast_mepo_max_facts
        val lazy_facts = facts_as_mepo_lazy_facts true ctxt
        fun run () = run_mepo_and_render timeout max_facts lazy_facts [] [] ctxt i st
    in if not (Config.get ctxt Phi_Proof_Store.enable_proof_store) then
      ((case run () of (st', _, _) => Seq.single st')
       handle Auto_Fail _ => Seq.empty
            | Timeout.TIMEOUT _ => Seq.empty)
    else
      let
        val thy = Proof_Context.theory_of ctxt
        val kws = Keyword.no_major_keywords (Thy_Header.get_keywords thy)

        fun evaluator limits prf cs =
              SOME (replay_mepo_proof kws limits i prf cs)
              handle Auto_Fail _ => NONE
                   | Timeout.TIMEOUT _ => NONE

        fun fallback _ =
              let val (st', prf_str, time) = run ()
               in ((time, prf_str), (ctxt, st')) end
      in
        ((case Phi_Proof_Store.try_cached_proof_by_hash_at i evaluator fallback (ctxt, st) of
            (_, (_, st')) => Seq.single st')
         handle Auto_Fail _ => Seq.empty
              | Timeout.TIMEOUT _ => Seq.empty)
      end
    end

fun fast_mepo_tac timeout ctxt i =
  with_concept_cache (fn ctxt' => fast_mepo_tac_in timeout ctxt' i) (no_term_bindings ctxt)

end


fun sledgehammer timeout_opt improved hasty kws override0 (ctxt,sequent) =
  let val (goal_term,_) = Logic.dest_implies (Thm.prop_of sequent)

      val failed_subgoal = Unsynchronized.ref (NONE : term option)

      val pass_thms  = filter (can (Attrib.eval_thms ctxt) o single)
      val pass_thms' = map_filter (fn th => try (rpair th o Attrib.eval_thms ctxt) [th])
      (* silently discard user-supplied OFCLASS lemmas at this entry point *)
      val drop_of_class =
        filter_out (fn (ths, _) => not (null ths) andalso List.all is_of_class_thm ths)
      val origin_add = drop_of_class (pass_thms' (#add override0))
      val origin_del = drop_of_class (pass_thms' (#del override0))

      val sbi = should_be_inserted ctxt
      val (ithms, sthms, OA) = fold_rev (fn (th', th) => fn (I,S,OA) =>
            if exists (sbi o Thm.prop_of) th'
            then (restore_ref' th :: I, S, OA)
            else (I, restore_ref' th :: S, (th', th) :: OA)
          ) origin_add ([],[],[])
      val ithm = if null ithms then "" else "insert " ^ space_implode " " ithms ^ ", "
      (* The user-declared \<phi>sledgehammer_simps join the simp set of the
         parallel classical branches.  Naming the bundle rather than splicing its
         members keeps the reference late-bound and costs nothing when empty. *)
      val sthm = " \<phi>sledgehammer_simps" ^
                 (if null sthms then "" else " " ^ space_implode " " sthms)
      val dthm = if null origin_del then ""
                 else " simp del: " ^ space_implode " " (map (restore_ref' o snd) origin_del)
      val athms = space_implode " " (map (restore_ref' o snd) origin_add)

      val override = {add=map snd OA, del = map snd origin_del, only = #only override0}
      val raw_override = {add = map snd origin_add, del = map snd origin_del, only = #only override0}

      val need_standard = need_standard_tac ctxt sequent

      val stat = Proof.theorem NONE (K I) [[(goal_term, [])]] ctxt
                 |> Proof.refine_primitive Pre_Simproc.pre_simproc_on_concl

      fun eval_prf_strs_stat [] _ = raise Auto_Fail Application_Fails
        | eval_prf_strs_stat [prf] stat = eval_prf_str_stat kws 30 NONE prf stat
        | eval_prf_strs_stat prfs stat =
            case Par_List.get_some (fn prf =>
                    SOME (eval_prf_str_stat kws 30 NONE prf stat)
                    handle Auto_Fail _ => NONE
                 ) prfs
              of SOME ret => ret
               | NONE => raise Auto_Fail Application_Fails

      fun goal_of s = #goal (Proof.raw_goal s)
      fun concept_goal s =
        Auto_Sledgehammer_Concept_Hooks.is_concept_goal (Proof.context_of s)
          (Thm.major_prem_of (goal_of s))

      (*Only the reduction is optional. Once it succeeds the branch must prove
        the conditions, with no second attempt on the original goal.*)
      fun reduce_concept s =
        SOME (eval_prf_str_stat kws 1 NONE (scoped "concept_fact (no_inst)") (silence_state s))
        handle Auto_Fail Application_Fails => NONE | Auto_Fail Timeout => NONE

      fun reduce_split s = if concept_goal s then reduce_concept s else NONE

      (*Share the reduction, outside the consumers' timeouts. Do not create a
        shared promise for ordinary goals or for raw_sledgehammer.*)
      val initial_step =
        if improved andalso concept_goal stat then Lazy.lazy (fn () => reduce_concept stat)
        else Lazy.value NONE

      fun prove_parts solve n (ps, state) =
        funpow n (fn (proofs, s) =>
          let val (text, next) = solve s in (text :: proofs, next) end) (ps, state)

      fun finish_parts (ps, st) =
        if Thm.no_prems st then ("(" ^ String.concatWith ",\n" (rev ps) ^ ")", st)
        else raise Auto_Fail Subgoal_unsolved

      fun hammer preprocess override (prf0,stat0) =
        let
          val N = Thm.nprems_of (goal_of stat0)
          val Ns = string_of_int N

          val _ = if N > 30 then (tracing ("The prompt generates too many subgoals (" ^
                                    string_of_int N ^ "). give up...");
                                  raise Auto_Fail Too_Many_Subgoals)
                            else ()

          val iter_timeout = Option.map (fn t => t + Time.fromSeconds 120) timeout_opt

          val (prfs, final_state) =
            funpow' N (fn j => fn (ps,s) =>
                        let val _ = tracing ("Sledgehammering on the " ^ string_of_int (N+1-j) ^
                                             "th goal (total " ^ Ns ^ ")")
                            fun do_iter current =
                            case sledgehammer_leading_subgoal timeout_opt override hasty current
                                            of NONE =>
                                  let val subgoal_raw = hd (Thm.prems_of (#goal (Proof.raw_goal s)))
                                      val params = Logic.strip_params subgoal_raw
                                      val hyps = Logic.strip_assums_hyp subgoal_raw
                                      val concl = Logic.strip_assums_concl subgoal_raw
                                      val concl0 = Logic.strip_assums_concl goal_term
                                      val _ = if not (concl aconv concl0)
                                        then (let
                                               val (hyps', concl') =
                                                 case (concl, hyps)
                                                   of (Const(\<^const_name>\<open>Trueprop\<close>, _)
                                                         $ Const(\<^const_name>\<open>False\<close>, _),
                                                       _ :: _) =>
                                                        (case List.last hyps
                                                           of Const(\<^const_name>\<open>Trueprop\<close>, _) $ A =>
                                                                (List.take (hyps, length hyps - 1),
                                                                 HOLogic.mk_Trueprop
                                                                   (HOLogic.mk_not A))
                                                            | _ => (hyps, concl))
                                                    | _ => (hyps, concl)
                                               fun close body =
                                                 fold_rev (fn (n, T) => fn b =>
                                                     Logic.all_const T $ Abs (n, T, b))
                                                   params body
                                               val whole =
                                                 Object_Logic.atomize_term ctxt
                                                   (close (Logic.list_implies (hyps', concl')))
                                               val concl_only =
                                                 Object_Logic.atomize_term ctxt (close concl')
                                          in case List.find (fn t => smart_size_of_term t <= 50)
                                                               [whole, concl_only]
                                               of SOME t => failed_subgoal := SOME t
                                                | NONE => ()
                                         end
                                        (* Object_Logic.atomize_term raises TERM on
                                           shapes it cannot atomize; that only costs
                                           us the nicer diagnostic, and the verdict
                                           below is the same either way. *)
                                        handle TERM _ => ())
                                        else ()
                                   in raise Auto_Fail Application_Fails
                                  end
                               | SOME prf => prf
                            (* this TIMEOUT used to escape bare, straight past every
                               caller that only knows the engine's own vocabulary *)
                            fun solve current =
                              (case iter_timeout of
                                SOME t => Timeout.apply t do_iter current
                              | NONE => do_iter current)
                              handle Timeout.TIMEOUT _ => raise Auto_Fail Timeout
                         in
                           (case preprocess s of
                             NONE => prove_parts solve 1 (ps, s)
                           | SOME (text, next) =>
                               let val siblings = Thm.nprems_of (goal_of s) - 1
                                   val k = Thm.nprems_of (goal_of next) - siblings
                               in prove_parts solve k (text :: ps, next) end)
                         end)
                     ((if prf0 = "" then [] else [prf0]),stat0)
        in finish_parts (prfs, #goal (Proof.goal final_state))
       end

      fun hammer' () =
        let val src1 = if need_standard
                       then "standard, " ^ ithm ^ "auto_split simp: "^ sthm ^ dthm
                       else ithm ^ "auto_split simp: "^ sthm ^ dthm
            val src2 = if need_standard
                       then "standard, " ^ ithm ^ "clarsimp_split simp: "^ sthm ^ dthm
                       else ithm ^ "clarsimp_split simp: "^ sthm ^ dthm
            fun auto () = SOME (eval_prf_str_stat kws 5 NONE src1 stat)
                          handle Auto_Fail _ => NONE
            fun clar () = SOME (eval_prf_str_stat kws 4 NONE src2 stat)
                          handle Auto_Fail _ => NONE
            val [r1, r2] = Par_List.map (fn f => f()) [auto, clar]
         in case r1 of
              SOME r => hammer reduce_split override r
            | NONE => (case r2 of
                SOME r => hammer reduce_split override r
              | NONE =>
                  (*Without a reduction this would duplicate bare_hammer.*)
                  (case Lazy.force initial_step of
                    NONE => raise Auto_Fail Application_Fails
                  | SOME step => hammer (K (SOME step)) raw_override ("", stat)))
        end

      fun bare_hammer () =
          hammer (K NONE) raw_override ("-", stat)

      fun expand_fact_refs origin =
        let
          fun nth_iv' i (Facts.FromTo (j,k) :: L) =
                if i < k-j+1 then SOME [Facts.Single (j+i)]
                else nth_iv' (i - (k-j+1)) L
            | nth_iv' i [Facts.From j] = SOME [Facts.Single (j+i)]
            | nth_iv' i (Facts.Single j :: L) = nth_iv' i (Facts.FromTo (j,j) :: L)
            | nth_iv' _ _ = NONE
          (*the selection that names the i-th of the N theorems of a fact reference: none
            only for the one theorem of a reference without a selection*)
          fun nth_iv N i iv =
            case iv
              of NONE => if N = 1 then NONE else SOME [Facts.Single (i+1)]
               | SOME ivs => nth_iv' i ivs  (*Facts.select keeps the order written*)
        in
          maps (fn (ths, (Facts.Named ((name, pos), iv), atts)) =>
              let val N = length ths
              in map_index (fn (i, th) =>
                  (restore_ref' (Facts.Named ((name, pos), nth_iv N i iv), atts), th)
                ) ths
              end
            | ([th], (fact_ref, atts)) => [(restore_ref' (fact_ref, atts), th)]
            | _ => []) origin
        end

      (*The initial state has just one goal. A reduction may leave zero or
        several; only the successful proof of each condition goes on record.*)
      fun prove_initial plain solve =
        (case Lazy.force initial_step of
          NONE => plain ()
        | SOME (text, s) =>
            let
              val st = goal_of s
              val parts = prove_parts (apfst scoped o solve) (Thm.nprems_of st) ([text], st)
            in finish_parts parts end)

      fun fastforce () =
        let
          val ctxt = Proof.context_of stat
          val user_add = expand_fact_refs origin_add
          val user_del = expand_fact_refs origin_del

          val local_lazy = facts_as_mepo_lazy_facts true ctxt
          val all_lazy = Lazy.lazy (fn () => facts_as_mepo_lazy_facts false ctxt)

          fun solve st =
            let
              fun stage timeout max_mf lazy_facts =
                let val (st', prf_str, _) =
                      run_mepo_and_render (Time.fromSeconds timeout)
                        max_mf lazy_facts user_add user_del ctxt 1 st
                in SOME (prf_str, st') end
                handle Auto_Fail _ => NONE | Timeout.TIMEOUT _ => NONE
            in
              (case get_first (fn run => run ())
                  [fn () => stage 6 0 [], fn () => stage 10 12 local_lazy,
                   fn () => stage 15 24 (Lazy.force all_lazy),
                   fn () => stage 15 50 (Lazy.force all_lazy)] of
                SOME result => result
              | NONE => raise Auto_Fail Application_Fails)
            end
        in prove_initial (fn () => solve (#goal (Proof.goal stat))) solve end

      fun smt () =
        let
          val src = "(smt " ^ athms ^ ")"
          fun plain () = eval_prf_str_stat kws 5 NONE src stat |> apsnd (#goal o Proof.goal)
          fun solve st =
            let val (_, (_, st')) = eval_prf_str kws 1
                  {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 5)}
                  src (Proof.context_of stat, st)
            in (src, st') end
        in prove_initial plain solve end

      (* Ground-evaluation backend: if the goal is variable-free, try to close
         it by code evaluation (the same oracle AoA's Compute uses).  The
         oracle itself rejects non-ground / non-executable goals, so this fails
         fast and cheaply otherwise. *)
      fun ground () =
        let val src = "ground_eval"
         in eval_prf_str_stat kws 5 NONE src stat
         |> apsnd (#goal o Proof.goal)
        end

      fun simp () =
        let val src = "(insert " ^ athms ^ ", simp)"
            val n0 = Thm.nprems_of (#goal (Proof.goal stat))
            val (ret, s') = eval_prf_str_stat kws 5 NONE src stat
         in if Thm.nprems_of (#goal (Proof.goal s')) + 1 = n0
          then (ret, #goal (Proof.goal s'))
          else raise Auto_Fail Application_Fails
        end

      (* The ONLY place the normaliser is installed: the exits of the search
         branches.  Anything that escapes a branch becomes engine vocabulary
         here, so a stray TIMEOUT / THM / TERM makes us try the next branch
         instead of blowing past every caller.  An Internal_Failure is a bug and
         goes straight up with its payload -- swallowing it would leave the user
         staring at "could not prove the goal" for, say, a typo in
         auto_sledgehammer_params. *)
      fun run_branch F =
        case Exn.capture_body F of
          Exn.Res r => SOME r
        | Exn.Exn exn =>
            (case Exn.capture_body (fn () => normalise exn) of
               Exn.Res _ => NONE                       (*unreachable: normalise always raises*)
             | Exn.Exn (Auto_Fail (Internal_Failure msg)) =>
                 raise Auto_Fail (Internal_Failure msg)
             | Exn.Exn (Auto_Fail _) => NONE
             | Exn.Exn e => Exn.reraise e)

      val prf = if improved
        then Par_List.get_some run_branch [
            ground,
            hammer',
            bare_hammer,
            fastforce,
            simp,
            smt
          ]
        else run_branch bare_hammer

   in case prf
   of SOME (prf, sequent') =>
        if hasty
        then ((Phi_Proof_Store.zero_times, "<cheat>"), (ctxt, sequent'))
        else let val composed = "Auto_Sledgehammer.pre_simproc_on_concl, " ^ prf
                 val _ = tracing ("[sledgehammer] verifying composed proof: " ^ quote composed)
                 (*a fixed wall-clock guard, not a recorded time: no CPU limit
                   (Thread_CPU.apply ignores a thread_cpu below 1 ms)*)
                 fun verify ctxt' st =
                   eval_prf_str kws 1 {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 180)}
                     composed (ctxt', st)
              in with_concept_cache verify ctxt sequent
             end
    | NONE => (case !failed_subgoal
                 of SOME t => raise Auto_Fail (Subgoal_Fail t)
                  | NONE => raise Auto_Fail Application_Fails)
  end


(* The PRIVATE pure-search unit.  It has no notion of a proof store at all: no
   key, no lookup, no write-back, no switches.  All of that sits one layer up in
   auto / all_auto, where a call computes its key exactly once.

   Its shape is fixed by async_prove, which drives it:
     Proof.context * thm -> (Phi_Proof_Store.times * string) * thm.
   The times HAVE to come out -- the caching layer records it, and the old code
   simply threw it away. *)
fun auto'i {improved, fact_override, timeout} (ctxt, sequent) =
  let
    val hasty = Config.get ctxt hasty_mode
    val kws = Keyword.no_major_keywords (
                      Thy_Header.get_keywords (Proof_Context.theory_of ctxt))
   (* val classical_timeout = Config.get ctxt classical_prover_timeout *)
    val found =
     ((* case Timeout.apply (Time.fromSeconds classical_timeout) (Timing.timing Seq.pull)
                            (auto_obligation_solver (ctxt, sequent))
        of ({elapsed=time,...}, SOME (sequent', _)) =>
            ((time,""), (ctxt, sequent'))
         | _ => (
            tracing "Proof search by default tactic fails. Invoking sledgehammer..."; *)
            sledgehammer timeout improved hasty kws fact_override (ctxt, sequent) )
      handle Timeout.TIMEOUT _ => (
        tracing "Proof search by default tactic times out. Invoking sledgehammer...";
        sledgehammer timeout improved hasty kws fact_override (ctxt, sequent) )
  in
    apsnd snd found   (*async_prove's `f` yields 'a * thm; drop the context*)
  end
(* val proof = sledgehammer_leading_subgoal stat *)

type options = {improved      : bool,
                async_mode    : async_mode,
                fact_override : Sledgehammer.fact_override,
                proof_id      : Phi_Proof_Store.proof_id option,
                timeout       : Time.time option,
                read_store    : bool option,
                write_store   : bool option}

local

(*NONE = follow the enable_proof_store config, i.e. behave exactly as this
  module did before the switch existed.*)
fun store_flag ctxt NONE = Config.get ctxt Phi_Proof_Store.enable_proof_store
  | store_flag _ (SOME b) = b

(*A timeout override reaches Sledgehammer through its own parameter string.*)
fun with_timeout NONE ctxt = ctxt
  | with_timeout (SOME t) ctxt =
      Config.map sledgehammer_params
        (fn s => "timeout = " ^ string_of_int (Time.toSeconds t)
                 ^ (if s = "" then "" else ", " ^ s)) ctxt

(*Joins wrap failures in Par_Exn even for a single future, which no Auto_Fail
  handler matches.  Re-establish the shape without assuming the solver's
  vocabulary: merge only when ALL failures are Auto_Fail (max rank, as in
  `normalise`), otherwise re-raise the first exception unchanged.  Interrupts
  win; the per-element test catches Interrupt_Breakdown inside a Par_Exn.*)
local
  fun flatten exn =
    case Par_Exn.dest exn of
      SOME (parts as _ :: _) => maps flatten parts
    | _ => [exn]   (*SOME [] is an interrupt container: keep it as itself*)
in
fun joins_norm futs =
  case Exn.capture_body (fn () => Future.joins futs) of
    Exn.Res r => r
  | Exn.Exn exn =>
      (Exception_Log.record_breakdown \<^unchecked_name>\<open>Phi_Sledgehammer_Solver.joins_norm\<close> exn;
       case flatten exn of
         [] => Exn.reraise exn
       | exns =>
           case find_first Exn.is_interrupt exns of
             SOME i => (Exception_Log.record_breakdown "Phi_Sledgehammer_Solver.joins_norm/flattened" i;
                        Exn.reraise i)
           | NONE =>
               if forall (fn Auto_Fail _ => true | _ => false) exns
               then raise Auto_Fail
                      (case map classify exns of
                         [] => raise Fail "joins_norm: empty"
                       | r :: rs =>
                           fold (fn r' => fn acc =>
                                   if reason_rank r' > reason_rank acc then r' else acc)
                                rs r)
               else Exn.reraise (hd exns))
end

(*Run `g` once the by-products are in.  Already fulfilled (the synchronous case)
  means running it NOW, before we return, so a synchronous call still records
  before it hands control back; otherwise it becomes a dependent task.  Either
  way the caller gets one future of the same shape, and the recording code is
  written once.  This is the one dependent task that is allowed to join.*)
fun after futs g =
  if forall Future.is_finished futs
  then Future.value (g (joins_norm futs))
  else singleton (Future.forks {name = \<^unchecked_name>\<open>\<phi>SH.record_proof\<close>, group = NONE,
                                deps = map Future.task_of futs, pri = 0,
                                interrupts = false})
         (fn () => g (joins_norm futs))

(*The lookup shared by auto and all_auto; k = how many leading subgoals the
  cached text must close (1, or all of them).  SOME on a hit that replays,
  exactly as eval_prf_str hands it back -- so its time is THIS replay's
  measurement, not the stored budget; NONE means: search -- and the message
  announcing that is printed here, where it is known why.

  Two keys, tried in order, each failing on its own.  An id hit that does not
  replay is tombstoned at once (invalidate_proof_cache, which prints "outdated")
  and the lookup falls through to the goal hash.  A hash hit that does replay
  is recorded under THIS call's id as it stands (promotion is a copy: the
  stored budget travels with the text); one that does not is forgotten in
  memory only (invalidate_proof_cache_by_hash: no frame).  The record that
  just failed under the id is not replayed again under the hash: same text
  and same time mean the same budget and the same outcome.

  eval_prf_str names the text of every replay that actually happens, so the
  traces here name only the keys.*)
fun replay_store k record {do_read, id, hash} (ctxt, sequent) =
  let
    val thy = Proof_Context.theory_of ctxt
    val kws = Keyword.no_major_keywords (Thy_Header.get_keywords thy)
    val nprem = Thm.nprems_of sequent
    (*NONE on Auto_Fail, eval_prf_str's whole failure vocabulary.  The
      comparison spells out what k means; it cannot fail, since eval_prf_str
      returns only once every exposed subgoal is closed.*)
    fun replay (time, prf) =
      \<^try>\<open>
        let val r as (_, (_, sequent')) =
              eval_prf_str kws k (Phi_Proof_Store.replay_limits time) prf (ctxt, sequent)
         in if Thm.nprems_of sequent' <= nprem - k then SOME r
            else raise Auto_Fail Subgoal_unsolved
        end
      catch Auto_Fail _ => NONE\<close>
    fun miss stale =
      (if stale then warning "A cached proof fails. Re-searching proofs..."
       else tracing ("Proof store miss, " ^ id);
       NONE)
    (*step 2: the goal hash; `failed` is the record step 1 gave up on, and
      its presence is what makes the situation stale*)
    fun by_hash failed =
      let val stale = is_some failed in
        case Phi_Proof_Store.get_cached_proof_by_hash thy hash of
          NONE => miss stale
        | SOME s =>
            (tracing ("[store] hash HIT for " ^ Hasher.hex hash);
             case (if failed = SOME s then NONE else replay s) of
               SOME r => (record s; SOME r)
             | NONE => (Phi_Proof_Store.invalidate_proof_cache_by_hash hash thy; miss true))
      end
    (*step 1: the proof id*)
    fun by_id () =
      case Phi_Proof_Store.get_cached_proof thy id of
        NONE => (tracing ("[store] MISS for id " ^ quote id); by_hash NONE)
      | SOME s =>
          (tracing ("[store] HIT for id " ^ quote id);
           case replay s of
             SOME r => SOME r
           | NONE => (Phi_Proof_Store.invalidate_proof_cache true id thy; by_hash (SOME s)))
  in if do_read then by_id () else miss false end

(*The write shared by auto and all_auto, the counterpart of replay_store: a
  proof found by the search, or one promoted from a goal-hash hit, goes into
  the store under this call's two keys.  `time` is already standard-machine
  time; the contract and the reason are at update_cached_proof.  A search site
  normalises its measurement; a promotion copies a stored record.*)
fun record_store {do_write, id, hash} ctxt (time, prf) =
  if do_write andalso not (Config.get ctxt hasty_mode)
  then Phi_Proof_Store.update_cached_proof (Proof_Context.theory_of ctxt)
         {id = id, hash = SOME hash, rewrites = false} (time, prf)
  else ()

in

fun auto_in (opts : options) ctxt0 sequent =
  (* Zero subgoals returns before anything else happens: no key (goal_at 1 would
     raise), no lookup, no record, no fork.  "-" means "nothing to do, nothing to
     replay". *)
  if Thm.no_prems sequent then (Future.value (Phi_Proof_Store.zero_times, "-"), sequent)
  else
  let
    val ctxt = with_timeout (#timeout opts) ctxt0
    val thy = Proof_Context.theory_of ctxt
    (* single-goal entry => key on the LEADING subgoal alone.  Hashing the whole
       proposition would move the key when the conclusion is replaced by a
       promise, so one obligation would key differently sync vs async. *)
    val hash = Hasher.goal_at 1 (ctxt, sequent)
    val id = case #proof_id opts of SOME s => s | NONE => Hasher.hex hash
    val do_read = store_flag ctxt (#read_store opts)
    val do_write = store_flag ctxt (#write_store opts)

    val record = record_store {do_write = do_write, id = id, hash = hash} ctxt

    fun search () =
      let val (_, futs, sequent') =
            async_prove (#async_mode opts) Leading
              (wrapper (auto'i {improved = #improved opts,
                                fact_override = #fact_override opts,
                                timeout = #timeout opts}))
              (ctxt, sequent)
          (*The log line is deliberately NOT gated on write_store: it reports what
            the search found, which is worth knowing whether or not we keep it.*)
          val out = after futs (fn [(time, prf)] =>
                                   let val text = scoped prf
                                    in tracing ("Find proof (" ^ id ^ ", " ^ Phi_Proof_Store.string_of_times time ^ "): \n" ^ text);
                                       record (Phi_Proof_Store.standard_time time, text); (time, text) end
                                 | _ => raise Fail "auto: async_prove Leading \
                                                   \yielded the wrong shape")
          val _ = if Future.is_finished out then ()
                  else Phi_Proof_Store.register_async_task (Future.task_of out) thy
       in (out, sequent') end
  in
    case replay_store 1 record {do_read = do_read, id = id, hash = hash} (ctxt, sequent) of
      SOME (r, (_, sequent')) => (Future.value r, sequent')
    | NONE => search ()
  end

fun all_auto_in (opts : options) ctxt0 sequent =
  if Thm.no_prems sequent then (Future.value (Phi_Proof_Store.zero_times, "-"), sequent)
  else
  let
    val ctxt = with_timeout (#timeout opts) ctxt0
    val thy = Proof_Context.theory_of ctxt
    val nprem = Thm.nprems_of sequent
    (* multi-goal entry => key on EVERY subgoal at once.  One call, one key, one
       record: the old code reused the caller's single id for all n subgoals, so
       each write overwrote the previous one. *)
    val hash = Hasher.all_goals (ctxt, sequent)
    val id = case #proof_id opts of SOME s => s | NONE => Hasher.hex hash
    val do_read = store_flag ctxt (#read_store opts)
    val do_write = store_flag ctxt (#write_store opts)

    val record = record_store {do_write = do_write, id = id, hash = hash} ctxt

    fun search () =
      let val (_, futs, sequent') =
            async_prove (#async_mode opts) Each_Goal
              (wrapper (auto'i {improved = #improved opts,
                                fact_override = #fact_override opts,
                                timeout = #timeout opts}))
              (ctxt, sequent)
          (*n subgoal proofs composed in order; each carries its own scope, so
            replaying the composition does not let the first method run away with
            all the goals.  Empty list cannot occur -- the entry short-circuits on
            zero subgoals -- so no "()" can ever be stored.*)
          val out = after futs (fn tps =>
                       let val time = fold (Phi_Proof_Store.add_times o fst) tps Phi_Proof_Store.zero_times
                           val text = "(" ^ String.concatWith ", "
                                              (map (scoped o snd) tps) ^ ")"
                        in tracing ("Find proof (" ^ id ^ ", " ^ Phi_Proof_Store.string_of_times time ^ "): \n" ^ text);
                           record (Phi_Proof_Store.standard_time time, text); (time, text) end)
          val _ = if Future.is_finished out then ()
                  else Phi_Proof_Store.register_async_task (Future.task_of out) thy
       in (out, sequent') end
  in
    (*k = nprem: the text speaks for every subgoal*)
    case replay_store nprem record {do_read = do_read, id = id, hash = hash} (ctxt, sequent) of
      SOME (tp, (_, sequent')) => (Future.value tp, sequent')
    | NONE => search ()
  end

end

(*The work of a call goes on in its future, on the context given here, which carries the table
  until the future is done.*)
fun auto opts ctxt = with_concept_cache (auto_in opts) (no_term_bindings ctxt)
fun all_auto opts ctxt = with_concept_cache (all_auto_in opts) (no_term_bindings ctxt)

fun insert_tac _ [] _ = all_tac
  | insert_tac ctxt facts i =
      EVERY (map (fn r => resolve_tac ctxt [Thm.forall_intr_vars r COMP_INCR revcut_rl] i) facts);

fun not_del parser (toks as (tok1 :: tok2 :: _)) =
      if Token.is_kind Token.Keyword tok2 andalso
         Token.is_kind Token.Ident tok1 andalso
         Token.content_of tok1 = "del" andalso
         Token.content_of tok2 = ":"
      then Scan.fail toks
      else parser toks
  | not_del parser toks = parser toks
  

fun override_parser toks = (
        Scan.repeat (   (Args.add |-- \<^keyword>\<open>:\<close> |-- Scan.repeat (not_del Parse.thm) >> rpair [])
                     || (Args.del |-- \<^keyword>\<open>:\<close> |-- Scan.repeat Parse.thm >>  pair []) )
     >> (fn LL => fold_rev (fn (A,D) => fn (A',D') => (A @ A', D @ D') ) LL ([],[])
               |> (fn (A,D) => {add = A, del = D, only = false})) ) toks

(* The four methods differ only in which entry point they drive and whether the
   improved multi-strategy search is used.  All four take async_mode = Sync (a
   method has to fail observably, which forking rules out) and turn the resulting
   Auto_Fail into a method error right here -- Internal_Failure keeping its own
   payload, since that payload is the whole reason the constructor exists and the
   generic "Fail to prove the goal" would eat it.  The id is computed BEFORE
   insert_tac, exactly as it always was, so `using foo by auto_sledgehammer` does
   not key on foo -- a pre-existing asymmetry, left alone deliberately. *)
fun sledgehammer_method key run improved = Scan.lift (
  override_parser >> (fn override => fn _ =>
  Method.CONTEXT_METHOD (fn uses => fn (ctxt,sequent) => Seq.make (fn () =>
    (* Isar does hand a method a state with no subgoals left, and the key must
       not be computed there: Hasher.goal_at 1 goes through Logic.get_goal, which
       raises outright when the index is out of range.  Nothing to prove, so
       return the state untouched -- which is what the entry point would have
       done anyway, only without raising on the way in. *)
    if Thm.no_prems sequent then SOME (Seq.Result (ctxt, sequent), Seq.empty)
    else
    let val id = Hasher.hex (key (ctxt, sequent))
        fun err () = error_message ctxt sequent
        val sequent' =
              case Seq.pull (Method.insert_tac ctxt uses 1 sequent)
                of SOME (ret, _) => ret
                 | NONE => error "Why the insert_tac can fail?"
     in SOME (
         (Seq.Result (ctxt, snd (run {improved = improved,
                                      async_mode = Sync,
                                      fact_override = override,
                                      proof_id = SOME id,
                                      timeout = NONE,
                                      read_store = NONE,
                                      write_store = NONE}
                                     ctxt sequent'))
          handle Auto_Fail (Internal_Failure msg) => Seq.Error (fn () => msg)
               | Auto_Fail _ => Seq.Error err),
         Seq.empty)
    end))))

val _ = Theory.setup (
Method.setup \<^binding>\<open>auto_sledgehammer\<close>
  (sledgehammer_method (Hasher.goal_at 1) auto true)
  "Apply sledgehammer transparently and record the outcome."
#>
Method.setup \<^binding>\<open>auto_sledgehammers\<close>
  (sledgehammer_method Hasher.all_goals all_auto true)
  "Apply sledgehammer repeatedly to all goals and record the outcome."
#>
Method.setup \<^binding>\<open>raw_sledgehammer\<close>
  (sledgehammer_method (Hasher.goal_at 1) auto false)
  "Apply sledgehammer transparently and record the outcome."
#>
Method.setup \<^binding>\<open>raw_sledgehammers\<close>
  (sledgehammer_method Hasher.all_goals all_auto false)
  "Apply sledgehammer repeated to every goals and record the outcome."
#>
Method.setup \<^binding>\<open>fast_mepo\<close>
  (Scan.lift (Scan.option Parse.nat) -- Method.sections Clasimp.clasimp_modifiers >>
    (fn (timeout_opt, _) =>
      let val timeout = Time.fromSeconds (case timeout_opt of SOME n => n | NONE => 10)
      in SIMPLE_METHOD' o fast_mepo_tac timeout end))
  "fastforce + smt with MePo-guided fact selection from local context"
)

end
