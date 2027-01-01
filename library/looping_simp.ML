signature LOOPING_SIMP = sig
  type config = {only_check_local: bool, ignore_cond: bool, local_ignore_cond: bool,
                 schematize_local_frees: bool}
  val simp_rule_may_loop : config -> Proof.context -> term -> bool

  (* The simplifier's option simp_conditions_once off, where the Isabelle tree has
     it (generic_mksimps).  With it on, a condition is proved once in a call of the
     simplifier and its theorem or failure answers from then on; a simproc with a
     state can answer differently the second time.  So every context that gets such
     simprocs must be made with this function *)
  val without_conditions_once : Proof.context -> Proof.context

  (* simprocs that fire once each; add_once_simprocs adds them to a context without
     conditions once, other users of thms_to_once_simprocs must do so themselves *)
  val thms_to_once_simprocs : Proof.context -> thm list -> simproc list
  val add_once_simprocs : thm list -> Proof.context -> Proof.context

  (* Split a list of facts into the looping simp rules, which a proof text
     installs as once-firing simprocs with the method once_simprocs, and the safe
     ones: non-equation facts and non-looping equations.  An equation whose left
     side, eta-contracted, is a schematic variable is safe: the simplifier never
     rewrites with it from left to right. *)
  val split_looping_simps : config -> Proof.context -> ('a * thm) list
                          -> {safe: ('a * thm) list, looping: ('a * thm) list}

  (* Whether a simp rule has conditions, and its two sides, the variables of its
     binders made schematic; NONE for a proposition that is no equation. *)
  val dest_simp_eq : term -> (bool * term * term) option
  (* The two sides differ only by a permutation of variables. *)
  val var_perm : term * term -> bool
end

structure Looping_Simp : LOOPING_SIMP = struct

type config = {only_check_local: bool, ignore_cond: bool, local_ignore_cond: bool,
               schematize_local_frees: bool}

local
  fun vperm (Var _, Var _) = true
    | vperm (Abs (_, _, s), Abs (_, _, t)) = vperm (s, t)
    | vperm (t1 $ t2, u1 $ u2) = vperm (t1, u1) andalso vperm (t2, u2)
    | vperm (t, u) = (t = u)

  val vars_set = Vars.build o Vars.add_vars
in
  fun var_perm (t, u) = vperm (t, u) andalso Vars.eq_set (apply2 vars_set (t, u))
end

(* whether a simp rule has conditions, and its two sides, the variables of its
   binders (\<And>, \<forall>) made schematic as mksimps makes them *)
fun dest_simp_eq prop =
  let
    fun go bvs _ (\<^Const>\<open>Pure.imp\<close> $ _ $ Q) = go bvs true Q
      | go bvs cond (\<^Const>\<open>Pure.all _\<close> $ Abs (name, T, body)) =
          go ((name, T) :: bvs) cond body
      | go bvs cond (\<^Const>\<open>Trueprop\<close> $ X) = go_obj bvs cond X
      | go bvs cond (\<^Const>\<open>Pure.eq _\<close> $ lhs $ rhs) = SOME (bvs, cond, lhs, rhs)
      | go _ _ _ = NONE
    and go_obj bvs _ (\<^Const>\<open>HOL.implies\<close> $ _ $ Q) = go_obj bvs true Q
      | go_obj bvs cond (\<^Const>\<open>HOL.All _\<close> $ Abs (name, T, body)) =
          go_obj ((name, T) :: bvs) cond body
      | go_obj bvs cond (\<^Const>\<open>HOL.eq _\<close> $ lhs $ rhs) = SOME (bvs, cond, lhs, rhs)
      | go_obj _ _ _ = NONE
    fun close (bvs, cond, lhs, rhs) =
      let
        val idx = maxidx_of_term prop + 1
        val vars = map_index (fn (i, (n, T)) => Var ((n, idx + i), T)) bvs
      in (cond, Term.subst_bounds (vars, lhs), Term.subst_bounds (vars, rhs)) end
  in Option.map close (go [] false prop) end

fun has_local_free_vars ctxt t =
  not (null (Variable.add_newly_fixed ctxt (Phi_Help.outer_context ctxt) t []))

fun schematize_local_frees ctxt pat0 =
  let
    val is_keep = Variable.is_fixed (Phi_Help.outer_context ctxt)
    val frees = Term.add_frees pat0 []
    val idx = maxidx_of_term pat0 + 1
    val (_, subst) = fold (fn (n, T) => fn (i, acc) =>
      if is_keep n then (i, acc)
      else (i + 1, (Free (n, T), Var ((n, i), T)) :: acc))
      frees (idx, [])
  in Term.subst_free subst pat0 end

fun simp_rule_may_loop (cfg: config) ctxt prop =
  case dest_simp_eq prop of
    NONE => false
  | SOME (cond, lhs, rhs) =>
      let val thy = Proof_Context.theory_of ctxt
          val has_local = has_local_free_vars ctxt lhs orelse has_local_free_vars ctxt rhs
          val pat = if #schematize_local_frees cfg
                    then schematize_local_frees ctxt lhs
                    else lhs
      in PLPR_Pattern.matches_subterm_of thy [] pat rhs
         andalso not (var_perm (lhs, rhs))
         andalso (not cond orelse #ignore_cond cfg
                  orelse (not (#local_ignore_cond cfg) orelse has_local))
         andalso (not (#only_check_local cfg) orelse has_local)
      end

(* rule, a conditional meta equation, instantiated to rewrite ct, its conditions
   proved as the simplifier's tactics prove them (solve_all_tac and
   generic_simp_tac in Pure/simplifier.ML); NONE also when the proof leaves an
   instance that the simplifier would not take (rewritec, mk_procrule): it
   instantiated a variable of ct, or left one on the right-hand side only.
   ct is eta-contracted, as the simplifier hands it to a simproc *)
fun prove_conditions ctxt rule ct =
  let
    val rule' = Thm.incr_indexes (Thm.maxidx_of_cterm ct + 1) rule
    val lhs = Thm.dest_equals_lhs (Drule.strip_imp_concl (Thm.cprop_of rule'))
    val (unsafe_solvers, _) = Simplifier.solvers ctxt
    val subgoal_tac = Simplifier.subgoal_tac (Simplifier.set_solvers unsafe_solvers ctxt)
    fun rewrites th =
      let val (lhs', rhs') = Logic.dest_equals (Thm.prop_of th) in
        Envir.eta_contract lhs' aconv Thm.term_of ct andalso
        subset (op =) (Term.add_vars rhs' [], Term.add_vars lhs' []) andalso
        subset (op =) (Term.add_tvars rhs' [], Term.add_tvars lhs' [])
      end
  in
    Thm.instantiate_beta (Thm.match (lhs, ct)) rule'
    |> SINGLE (DEPTH_SOLVE ((subgoal_tac THEN_ALL_NEW K no_tac) 1))
    |> Option.map (Drule.flexflex_unique (SOME ctxt))
    |> Option.mapPartial (Option.filter rewrites)
  end handle Pattern.MATCH => NONE

(* A rule counts as used once it rewrites; a conditional one only when its
   conditions are proved, and a failed proof of conditions gives back what it
   used.  Inside one outermost proof of conditions each conditional rule is
   tried at most once (tried), at the first of its redexes met there, or the
   attempts grow with the factorial of the number of rules.  One simproc per
   rule: a fact given twice (under two names) would rewrite twice *)
fun thms_to_once_simprocs ctxt (thms: thm list) : simproc list =
  let
    val meta_rules = distinct Thm.eq_thm_prop (maps (Raw_Simplifier.mksimps ctxt) thms)
    val used = Unsynchronized.ref ([] : int list)
    val tried = Unsynchronized.ref ([] : int list)
    fun mk_once (i, rule) =
      let
        val (lhs, _) = Logic.dest_equals
              (Logic.strip_imp_concl (Thm.prop_of rule))
        fun proc ctxt ct =
          if member (op =) (!used) i orelse member (op =) (!tried) i then NONE
          else if Thm.no_prems rule then (used := i :: !used; SOME rule)
          else
            let
              val saved = !used
              val result =
                if null (!tried)
                then Unsynchronized.setmp tried [i] (prove_conditions ctxt rule) ct
                else (tried := i :: !tried; prove_conditions ctxt rule ct)
            in
              (case result of
                NONE => (used := saved; NONE)
              | some => (used := i :: !used; some))
            end
      in
        SOME (Simplifier.make_simproc ctxt
          { name = "once_simproc_" ^ string_of_int i,
            kind = Simplifier.Simproc,
            lhss = [lhs],
            proc = K proc,
            identifier = [] })
      end handle TERM _ => NONE
  in map_filter I (map_index mk_once meta_rules) end

val get_conditions_once =
  @{optional_feature Raw_Simplifier.conditions_once :: \<open>bool Config.T\<close>}

fun without_conditions_once ctxt =
  (case get_conditions_once (Proof_Context.theory_of ctxt) of
    SOME conditions_once => Config.put conditions_once false ctxt
  | NONE => ctxt)

fun add_once_simprocs thms ctxt =
  (case thms_to_once_simprocs ctxt thms of
    [] => ctxt
  | simprocs => fold Simplifier.add_proc simprocs (without_conditions_once ctxt))

fun split_looping_simps cfg ctxt facts =
  let
    fun var_lhs prop =
      (case dest_simp_eq prop of
        SOME (_, lhs, _) => is_Var (Envir.eta_contract lhs)
      | NONE => false)
    val (looping, safe) = List.partition (fn (_, th) =>
        let val prop = Thm.prop_of th
        in not (var_lhs prop) andalso simp_rule_may_loop cfg ctxt prop end) facts
  in {safe = safe, looping = looping} end

(* "once_simprocs thms in \<open>m\<close>": m in the context with the once-firing simprocs
   of thms, made anew at each run; shaped like the method use, but it extends the
   context and passes the facts through.  A method after another in a sequence is
   made in the context of the sequence, not in what the one before gives, so a
   method that only changes the context would not do *)
val _ = Theory.setup (
  Method.setup \<^binding>\<open>once_simprocs\<close>
    (Attrib.thms -- (Scan.lift (Parse.$$$ "in") |-- Method.text_closure) >>
      (fn (thms, text) => fn ctxt => fn facts =>
        Method.evaluate_runtime text (add_once_simprocs thms ctxt) facts))
    "a method with the simp rules as simprocs that fire once each"
)

end
