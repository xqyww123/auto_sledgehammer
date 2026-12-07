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
