theory Test_Staged_Fastforce
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

declare [[enable_proof_store = false]]

section \<open>Test: \<open>fast_mepo_tac\<close> basic functionality after refactoring\<close>

text \<open>
  Sanity check that \<open>fast_mepo_tac\<close> still works after the
  \<open>run_mepo_and_render\<close> signature change.  This goal is trivially solvable
  by \<open>fastforce\<close> without needing MePo-selected facts.
\<close>

lemma trivial_fastforce: "1 + 1 = (2::nat)"
  by (tactic \<open>
    Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 5) \<^context> 1
  \<close>)

lemma trivial_fastforce2: "\<lbrakk> (x::nat) < y; y < z \<rbrakk> \<Longrightarrow> x < z"
  by (tactic \<open>
    Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 5) \<^context> 1
  \<close>)


section \<open>Test: \<open>fast_mepo_tac\<close> with proof-local facts\<close>

text \<open>
  \<open>test_fn\<close> is opaque; the proof-local \<open>have\<close> binds a rewrite rule that
  MePo should select.
\<close>

definition test_fn :: "nat \<Rightarrow> nat" where
  "test_fn x = Suc (Suc x)"

lemma mepo_finds_proof_local_fact: "test_fn (test_fn x) = x + 4"
proof -
  have h: "test_fn x = x + 2" for x
    unfolding test_fn_def by simp
  show ?thesis
    by (tactic \<open>
      Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 10) \<^context> 1
    \<close>)
qed


section \<open>Test: \<open>fast_mepo_tac\<close> on subgoal \<open>i > 1\<close>\<close>

lemma subgoal_two: "True" "1 + 2 = (3::nat)"
proof -
  show "True" ..
  show "1 + 2 = (3::nat)"
    by (tactic \<open>
      Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 5) \<^context> 1
    \<close>)
qed


section \<open>Test: looping simp filtering in MePo path\<close>

text \<open>
  A looping rule among locally visible facts should be caught by
  \<open>split_looping_simps\<close> inside \<open>run_mepo_and_render\<close>, preventing divergence.
\<close>

axiomatization loop_f :: "nat \<Rightarrow> nat" where
  loop_ax: "loop_f x = loop_f x + 0"

lemma loop_not_diverge: "loop_f 0 = loop_f 0"
  by (tactic \<open>
    Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 5) \<^context> 1
  \<close>)


section \<open>Test: the proof text of a run with a looping rule replays\<close>

text \<open>
  The run has the looping rule as a once-firing simproc; the text installs it so
  again (\<open>once_simprocs\<close>), so replaying the text proves the goal too.
\<close>

axiomatization once_f once_g :: "nat \<Rightarrow> nat" and once_a :: nat where
  once_loop: "once_f x = once_f (once_g x)" and once_fin: "once_f (once_g once_a) = 7"

ML_val \<open>
  val ctxt = \<^context>;
  val st = Goal.init @{cprop "once_f once_a = 7"};
  val (st', prf, _) =
    Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 0 []
      [("once_loop", @{thm once_loop}), ("once_fin", @{thm once_fin})] [] ctxt 1 st;
  val _ = \<^assert> (Thm.no_prems st');
  val _ = \<^assert> (String.isPrefix "(Auto_Sledgehammer.once_simprocs once_loop in " prf);
  val kws = Keyword.no_major_keywords (Thy_Header.get_keywords \<^theory>);
  val limits = {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 30)};
  (*raises unless the text proves the goal*)
  val _ = Phi_Sledgehammer_Solver.replay_mepo_proof kws limits 1 prf (ctxt, st);
\<close>


section \<open>Test: a conditional looping rule is used only when its conditions are proved\<close>

text \<open>The condition fails at the first redex \<open>cf ca\<close>; the rule is left for \<open>cf cb\<close>.\<close>

axiomatization cf cg :: "nat \<Rightarrow> nat" and cP cQ :: "nat \<Rightarrow> bool"
  and ch :: "nat \<Rightarrow> nat \<Rightarrow> nat" and ca cb :: nat where
  c_loop: "cP x \<Longrightarrow> cf x = cf (cg x)" and c_b: "cP cb" and
  c_fin: "cQ (ch (cf ca) (cf (cg cb)))"

lemma "cQ (ch (cf ca) (cf cb))"
  by (Auto_Sledgehammer.once_simprocs c_loop in \<open>simp add: c_b c_fin\<close>)

text \<open>The failed proof of the condition of \<open>d_loop1\<close> at \<open>df1 da\<close> uses \<open>d_loop2\<close>;
  \<open>d_loop2\<close> is given back, for \<open>df2 db\<close>.\<close>

axiomatization df1 df2 dg :: "nat \<Rightarrow> nat" and dP :: "nat \<Rightarrow> bool"
  and dQ :: "nat \<Rightarrow> nat \<Rightarrow> bool" and da db :: nat where
  d_loop1: "dP (df2 x) \<Longrightarrow> df1 x = df1 (dg x)" and
  d_loop2: "df2 x = df2 (dg x)" and
  d_fin: "dQ (df1 da) (df2 (dg db))"

lemma "dQ (df1 da) (df2 db)"
  by (Auto_Sledgehammer.once_simprocs d_loop1 d_loop2 in \<open>simp add: d_fin\<close>)

text \<open>A conditional looping rule fires in the proof of the conditions of another:
  the condition \<open>eP (ek ea)\<close> of \<open>e_loop1\<close> needs \<open>e_loop2\<close>.\<close>

axiomatization ef eg ek :: "nat \<Rightarrow> nat" and eP eQ :: "nat \<Rightarrow> bool" and ea :: nat where
  e_loop1: "eP (ek x) \<Longrightarrow> ef x = ef (eg x)" and
  e_loop2: "eQ x \<Longrightarrow> ek x = ek (eg x)" and
  e_a: "eQ ea" and e_k: "eP (ek (eg ea))" and e_fin: "eQ (ef (eg ea))"

lemma "eQ (ef ea)"
  by (Auto_Sledgehammer.once_simprocs e_loop1 e_loop2 in \<open>simp add: e_a e_k e_fin\<close>)

text \<open>A conditional rule that has rewritten is used up, though its condition holds again.\<close>

axiomatization af ag :: "nat \<Rightarrow> nat" and aP aQ :: "nat \<Rightarrow> bool" and aa :: nat where
  a_loop: "aP x \<Longrightarrow> af x = af (ag x)" and a_all: "aP x" and a_fin: "aQ (af (ag aa))"

lemma "aQ (af aa)"
  by (Auto_Sledgehammer.once_simprocs a_loop in \<open>simp add: a_all a_fin\<close>)

text \<open>A rule given twice, as a fact selected under two names, still rewrites once.\<close>

ML_val \<open>
  val ctxt = \<^context> |> put_simpset HOL_basic_ss |> Simplifier.add_simp @{thm a_all}
    |> Looping_Simp.add_once_simprocs @{thms a_loop a_loop};
  val _ = \<^assert> (Thm.term_of (Thm.rhs_of (Simplifier.rewrite ctxt \<^cterm>\<open>af aa\<close>))
    aconv \<^term>\<open>af (ag aa)\<close>);
\<close>

text \<open>The proof of the condition at \<open>cf ?y\<close> instantiates \<open>?y\<close>, so the instance does not
  rewrite \<open>cf ?y\<close>; the rule is left for \<open>cf cb\<close>.\<close>

ML_val \<open>
  val ctxt = Looping_Simp.add_once_simprocs @{thms c_loop} \<^context>;
  val goal =
    Term.subst_atomic [(\<^term>\<open>ca\<close>, Var (("y", 0), \<^typ>\<open>nat\<close>))]
      @{prop "cP cb \<Longrightarrow> cQ (ch (cf ca) (cf cb))"};
  val st = Goal.init (Thm.cterm_of ctxt goal);
  val st' = Seq.hd (asm_full_simp_tac ctxt 1 st);
  val _ = \<^assert> (Term.exists_subterm (fn t => t aconv \<^term>\<open>cf (cg cb)\<close>) (Thm.prop_of st'));
\<close>

text \<open>The proof of the condition at \<open>xf xc\<close> leaves \<open>?y\<close> on the right-hand side only, so the
  simplifier would not take the instance; the rule is left for \<open>xf xd\<close>.\<close>

axiomatization xf xg :: "nat \<Rightarrow> nat" and xR :: "nat \<Rightarrow> nat \<Rightarrow> bool"
  and xQ :: "nat \<Rightarrow> nat \<Rightarrow> bool" and xc xd :: nat where
  x_loop: "xR x y \<Longrightarrow> xf x = xf (xg y)" and x_c: "xR xc b" and
  x_fin: "xQ (xf xc) (xf (xg 0))"

lemma "xR xd 0 \<Longrightarrow> xQ (xf xc) (xf xd)"
  by (Auto_Sledgehammer.once_simprocs x_loop in \<open>simp add: x_c x_fin\<close>)

text \<open>A left-hand side that is a higher-order pattern: the instance is beta-normal, as the
  simplifier takes it, whether the proof of the condition instantiates a variable (\<open>h_loop2\<close>)
  or not (\<open>h_loop1\<close>).\<close>

axiomatization hS :: "(nat \<Rightarrow> nat) \<Rightarrow> nat" and hP :: "(nat \<Rightarrow> nat) \<Rightarrow> bool"
  and hk :: "nat \<Rightarrow> nat \<Rightarrow> nat" and hQ :: "nat \<Rightarrow> bool"
  and hR :: "(nat \<Rightarrow> nat) \<Rightarrow> nat \<Rightarrow> bool" where
  h_loop1: "hP F \<Longrightarrow> hS (\<lambda>x. Suc (F x)) = hS F" and
  h_loop2: "hR F y \<Longrightarrow> hS (\<lambda>x. Suc (F x)) = hS F"

lemma "hP (\<lambda>x. hk x x) \<Longrightarrow> hQ (hS (\<lambda>x. hk x x)) \<Longrightarrow> hQ (hS (\<lambda>x. Suc (hk x x)))"
  by (Auto_Sledgehammer.once_simprocs h_loop1 in \<open>simp\<close>)

lemma "hR (\<lambda>x. hk x x) 0 \<Longrightarrow> hQ (hS (\<lambda>x. hk x x)) \<Longrightarrow> hQ (hS (\<lambda>x. Suc (hk x x)))"
  by (Auto_Sledgehammer.once_simprocs h_loop2 in \<open>simp\<close>)

text \<open>Rules whose conditions hold a redex of every rule and fail: each is tried at most
  once in one outermost proof of conditions, so this ends at once.\<close>

ML_val \<open>
  val n = 8;
  val fs = map (fn i => "f" ^ string_of_int i) (1 upto n);
  val (_, ctxt) = \<^context> |> Proof_Context.add_fixes
    (map (fn f => (Binding.name f, SOME \<^typ>\<open>nat \<Rightarrow> nat\<close>, NoSyn)) ("g" :: fs) @
     [(Binding.name "a", SOME \<^typ>\<open>nat\<close>, NoSyn),
      (Binding.name "C", SOME (replicate n \<^typ>\<open>nat\<close> ---> \<^typ>\<open>bool\<close>), NoSyn)]);
  fun args x = space_implode " " (map (fn f => "(" ^ f ^ " " ^ x ^ ")") fs);
  val rules = map (fn f =>
    Thm.assume (Thm.cterm_of ctxt (Syntax.read_prop ctxt
      ("\<And>x. C " ^ args "x" ^ " \<Longrightarrow> " ^ f ^ " x = " ^ f ^ " (g x)")))
    |> Thm.forall_elim_vars 0) fs;
  val goal = Thm.cterm_of ctxt (Syntax.read_prop ctxt ("C " ^ args "a"));
  (*about 13 ms; without the bound, beyond 20 s*)
  val _ = Timeout.apply (Time.fromSeconds 10) (fn () =>
    Seq.pull (Clasimp.fast_force_tac (Looping_Simp.add_once_simprocs rules ctxt) 1
      (Goal.init goal))) ();
\<close>


section \<open>Test: a fact the user deletes is not used, though MePo suggests it\<close>

lemma
  assumes h: "once_f once_a = 7"
  shows "once_f once_a = 7"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val st = Goal.init @{cprop "once_f once_a = 7"};
    val pool = Phi_Sledgehammer_Solver.facts_as_mepo_lazy_facts true ctxt;
    fun run del =
      Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 8 pool [] del ctxt 1 st;
    val _ = run [];
    (*fastforce fails without h; a text that does not parse would fail otherwise*)
    val _ = \<^assert>
      ((ignore (run [("h", @{thm h})]); false)
        handle Phi_Sledgehammer_Solver.Auto_Fail Phi_Sledgehammer_Solver.Application_Fails => true);
  \<close>
  oops


section \<open>Test: facts whose clause cannot apply, deletions, names that need quotes\<close>

consts once_P :: "nat \<Rightarrow> bool"
axiomatization where once_P0 [simp]: "once_P 0"

ML_val \<open>
  val ctxt = \<^context>;
  fun run goal add del =
    Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 0 [] add del ctxt 1
      (Goal.init (Thm.cterm_of ctxt goal));
  (*the cong del of a congruence whose head is a variable raises SIMPLIFIER: left out*)
  val _ = run @{prop "(1::nat) + 1 = 2"} [] [("arg_cong", @{thm arg_cong})];
  (*a fact of unknown kind is added by simp and deleted by simp del*)
  val _ = \<^assert> (Phi_Sledgehammer_Solver.infer_type_of_rule "once_P0" @{thm once_P0} =
    Phi_Sledgehammer_Solver.T_UNKNOWN);
  val _ = \<^assert>
    ((ignore (run @{prop "once_P 0"} [] [("once_P0", @{thm once_P0})]); false)
      handle Phi_Sledgehammer_Solver.Auto_Fail Phi_Sledgehammer_Solver.Application_Fails => true);
\<close>

lemma
  assumes "h h": "once_f once_a = 7"
  shows "once_f once_a = 7"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val pool = Phi_Sledgehammer_Solver.facts_as_mepo_lazy_facts true ctxt;
    val (_, prf, _) =
      Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 8 pool [] [] ctxt 1
        (Goal.init @{cprop "once_f once_a = 7"});
    val _ = \<^assert> (String.isSubstring "\"h h\"" prf);
  \<close>
  oops


end
