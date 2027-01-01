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

text \<open>A condition that failed when a rule fired in it is proved anew once the rule is used up,
  also where the simplifier has the option \<open>simp_conditions_once\<close>.\<close>

axiomatization nf ng nh nk :: "nat \<Rightarrow> nat" and nP :: "nat \<Rightarrow> bool" and nb :: nat where
  n_loop: "nf x = nf (ng x)" and n_fact: "nP (nf nb)" and n_cond: "nP (nf x) \<Longrightarrow> nh x = nk x"

ML_val \<open>
  val ctxt = \<^context> |> put_simpset HOL_basic_ss |> Simplifier.add_simps @{thms n_fact n_cond}
    |> Looping_Simp.add_once_simprocs @{thms n_loop};
  val _ = \<^assert> (Thm.term_of (Thm.rhs_of (Simplifier.rewrite ctxt \<^cterm>\<open>(nh nb, nh nb)\<close>))
    aconv \<^term>\<open>(nh nb, nk nb)\<close>);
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
    (*the pool's facts are given: the text keeps today's form*)
    val _ = \<^assert> (not (String.isPrefix "(Auto_Sledgehammer.not_visible" prf));
  \<close>
  oops


section \<open>Tests of the fastforce branch\<close>

text \<open>Every attempt log is printed; every text that proves replays under the store's limits.\<close>

ML \<open>
structure FF_Test =
struct

structure S = Phi_Sledgehammer_Solver

fun goal ctxt s = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s))

fun override add del =
  {add = map (fn name => (Facts.named name, [])) add,
   del = map (fn name => (Facts.named name, [])) del, only = false} : Sledgehammer.fact_override
val no_override = override [] []

(*a fact as MePo returns it, "name" or "name(i)"*)
fun fact ctxt name =
  ((name, (ATP_Problem_Generate.Global, ATP_Problem_Generate.General)),
    (case space_explode "(" name of
      [n, i] => nth (Proof_Context.get_thms ctxt n) (the (Int.fromString i) - 1)
    | _ => Proof_Context.get_thm ctxt name)) : Sledgehammer_Fact.fact

fun string_of_end S.Proved = "proof"
  | string_of_end S.Gave_Up = "gave up"
  | string_of_end S.Limit = "limit"
  | string_of_end (S.Error s) = "error: " ^ s
  | string_of_end S.Skipped = "skipped"

fun show log =
  List.app (fn {name, text, facts, ended, times} : S.fastforce_attempt =>
    writeln ("[ff] " ^ name ^ ": " ^ string_of_end ended ^ ", " ^
      Phi_Proof_Store.string_of_times times ^ ", " ^ string_of_int (length facts) ^ " facts: " ^
      text)) log

fun ran log = filter (fn {ended, ...} : S.fastforce_attempt => ended <> S.Skipped) log
fun in_text name ({facts, ...}: S.fastforce_attempt) = exists (fn (n, _) => n = name) facts
fun count origin ({facts, ...}: S.fastforce_attempt) =
  length (filter (fn (_, o') => o' = origin) facts)
fun attempt name log = the (find_first (fn a : S.fastforce_attempt => #name a = name) log)

(*a text replays under the store's limits for the times it took*)
fun replays ctxt st (text, times) =
  ignore (S.replay_mepo_proof
    (Keyword.no_major_keywords (Thy_Header.get_keywords (Proof_Context.theory_of ctxt)))
    (Phi_Proof_Store.replay_limits (Phi_Proof_Store.standard_time times)) 1 text (ctxt, st))

(*an entry on the leading subgoal of st: its result, its attempts and its wall time; a text
  that proves replays*)
fun run entry ctxt override st =
  let
    val t0 = Time.now ()
    val (result, log) = entry override ctxt 1 st
    val wall = Time.now () - t0
    val _ = show log
    val _ = writeln ("[ff] wall " ^ Time.toString wall)
    val _ =
      (case (result, find_first (fn {ended, ...} : S.fastforce_attempt => ended = S.Proved) log) of
        (SOME (text, _), SOME {times, ...}) => replays ctxt st (text, times)
      | (NONE, NONE) => ()
      | _ => error "a result without a proving attempt")
  in (result, log, wall) end

val staged = run S.staged_fastforce
val plain = run S.plain_fastforce

(*whether a wall time is within a deadline of s seconds, as Timeout.end_time scales it, and 1 s*)
fun within_deadline s wall = wall <= Timeout.scale_time (Time.fromSeconds s) + Time.fromSeconds 1

fun kept ctxt given names = S.fastforce_kept_list ctxt given (map (fact ctxt) names)

end
\<close>


subsection \<open>A fact that the context has in its role is in no text; a statement stands once\<close>

text \<open>MePo selects \<open>ff_fun.simps(2)\<close> and \<open>ff_fun_again\<close> for the goal below; it does not
  select \<open>ff_fun.simps(1)\<close> for a goal on \<open>ff_fun (Suc (Suc 0))\<close>.\<close>

fun ff_fun :: "nat \<Rightarrow> nat" where
  "ff_fun 0 = 1" | "ff_fun (Suc n) = 2 * ff_fun n"

lemmas ff_fun_again = ff_fun.simps(2)

ML_val \<open>
  val ctxt = \<^context>;
  val (_, log, _) =
    FF_Test.staged ctxt FF_Test.no_override (FF_Test.goal ctxt "ff_fun (Suc n) = 2 * ff_fun n");
  val names = maps (map #1 o #facts) (FF_Test.ran log);
  val _ = \<^assert> (not (exists (String.isPrefix "ff_fun.simps") names));
  val _ = \<^assert> (not (member (op =) names "ff_fun_again"));
\<close>

ML_val \<open>
  val ctxt = Simplifier.del_simps @{thms ff_fun.simps} \<^context>;
  val (result, log, _) =
    FF_Test.staged ctxt FF_Test.no_override (FF_Test.goal ctxt "ff_fun (Suc n) = 2 * ff_fun n");
  val _ = \<^assert> (is_some result);
  val ran = FF_Test.ran log;
  val _ = \<^assert> (exists (fn a =>
    FF_Test.in_text "ff_fun.simps(2)" a orelse FF_Test.in_text "ff_fun_again" a) ran);
  val _ = \<^assert> (not (exists (fn a =>
    FF_Test.in_text "ff_fun.simps(2)" a andalso FF_Test.in_text "ff_fun_again" a) ran));
  (*the kept list directly*)
  val _ = \<^assert>
    (length (FF_Test.kept ctxt [] ["ff_fun.simps(2)", "ff_fun_again"]) = 1);
\<close>

consts ff_P :: "nat \<Rightarrow> bool" ff_Q :: "nat \<Rightarrow> bool"
axiomatization where ffI [intro]: "ff_P x \<Longrightarrow> ff_Q x"

ML_val \<open>\<^assert> (null (FF_Test.kept \<^context> [] ["ffI"]))\<close>

ML_val \<open>\<^assert> (FF_Test.kept (\<^context> delrules @{thms ffI}) [] ["ffI"] = [("ffI", "intro")])\<close>


subsection \<open>Induction and case rules, and variables at the head\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val kept =
    FF_Test.kept ctxt []
      ["nat_less_induct", "nat.exhaust", "ext", "add_left_imp_eq", "linorder_neqE_nat"];
  val _ = writeln (commas (map (fn (n, c) => n ^ " " ^ c) kept));
  val _ = \<^assert> (kept = [("linorder_neqE_nat", "elim")]);
  val (_, _, wall) =
    FF_Test.staged ctxt FF_Test.no_override
      (FF_Test.goal ctxt "(n::nat) < m \<Longrightarrow> m < n + 2 \<Longrightarrow> m = Suc n");
  val _ = \<^assert> (FF_Test.within_deadline 20 wall);
\<close>


subsection \<open>Roles by the name hint\<close>

inductive ff_ev :: "nat \<Rightarrow> bool" where
  "ff_ev 0" | "ff_ev n \<Longrightarrow> ff_ev (Suc (Suc n))"

definition ff_d :: nat where "ff_d = 5"

ML_val \<open>
  val ctxt = \<^context>;
  val kept = FF_Test.kept ctxt [] ["ff_ev.intros(2)", "ff_d_def"];
  val _ = \<^assert> (kept = [("ff_ev.intros(2)", "intro"), ("ff_d_def", "iff")]);
  val (_, prf, _) =
    Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 0 []
      [("ff_ev.intros(1)", @{thm ff_ev.intros(1)}), ("ff_ev.intros(2)", @{thm ff_ev.intros(2)})]
      [] ctxt 1 (FF_Test.goal ctxt "ff_ev (Suc (Suc 0))");
  val _ = \<^assert> (String.isSubstring "intro: ff_ev.intros(1) ff_ev.intros(2)" prf);
\<close>


subsection \<open>The loop test after the role, and its guard\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val (_, prf, _) =
    Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 0 []
      [("Collect_cong", @{thm Collect_cong})] [] ctxt 1
      (FF_Test.goal ctxt "{x. x = (1::nat)} = {x. 1 = x}");
  val _ = writeln prf;
  val _ = \<^assert> (not (String.isSubstring "once_simprocs" prf));
  val _ = \<^assert> (String.isSubstring "cong: Collect_cong" prf);
  (*a selected equation whose right side holds an instance of its left*)
  val _ = \<^assert> (null (FF_Test.kept ctxt [] ["loop_ax"]));
\<close>

lemma
  fixes f g h :: "nat \<Rightarrow> nat"
  assumes inj: "\<And>x y. f x = f y \<Longrightarrow> x = y" and fab: "f a = f b"
    and unfold: "\<And>n. f n = g (f (h n))" and fin: "g (f (h a)) = c"
  shows "a = b" "f a = c"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    (*the text of "proof", which has the facts of the proof*)
    fun run goal =
      #text (FF_Test.attempt "proof"
        (#2 (FF_Test.staged ctxt FF_Test.no_override (FF_Test.goal ctxt goal))));
    val prf1 = run "a = b";
    val prf2 = run "f a = c";
    (*inj is inserted: its left side is a variable, which the loop test does not test*)
    val _ = \<^assert> (String.isPrefix "(insert " prf1 andalso String.isSubstring "inj" prf1);
    (*unfold fires once and is not inserted*)
    val _ = \<^assert> (String.isSubstring "once_simprocs unfold" prf2);
    val _ = \<^assert> (not (String.isSubstring "insert unfold" prf2) andalso
      not (String.isSubstring " unfold," prf2));
    (*two texts of the stored form replay, one with insert, one with once_simprocs*)
    val kws = Keyword.no_major_keywords (Thy_Header.get_keywords \<^theory>);
    val limits = {thread_cpu = Time.fromSeconds 5, wall = SOME (Time.fromSeconds 30)};
    val _ =
      Phi_Sledgehammer_Solver.replay_mepo_proof kws limits 1
        "(insert fin, fastforce del: disjCI insertCI intro: disjCI insertCI)"
        (ctxt, FF_Test.goal ctxt "g (f (h a)) = c");
    val _ =
      Phi_Sledgehammer_Solver.replay_mepo_proof kws limits 1
        "(Auto_Sledgehammer.once_simprocs unfold in \<open>fastforce del: disjCI insertCI intro: disjCI insertCI simp: fin\<close>)"
        (ctxt, FF_Test.goal ctxt "f a = c");
  \<close>
  oops


subsection \<open>The proof's facts and the theory's\<close>

lemma
  fixes c :: "nat \<Rightarrow> nat"
  assumes h: "c 1 = 1" "c 2 = 2" "c 3 = 3" "c 4 = 4" "c 5 = 5" "c 6 = 6" "c 7 = 7" "c 8 = 8"
    "c 9 = 9" "c 10 = 10" "c 11 = 11" "c 12 = 12" "c 13 = 13" "c 14 = 14" "c 15 = 15"
    "c 16 = 16" "c 17 = 17" "c 18 = 18" "c 19 = 19" "c 20 = 20"
  shows "c 0 + c 21 = 7"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val (_, log, _) =
      FF_Test.staged ctxt FF_Test.no_override (FF_Test.goal ctxt "c 0 + c 21 = 7");
    val proof = FF_Test.attempt "proof" log;
    val theory = FF_Test.attempt "theory 8" log;
    val n = FF_Test.count Phi_Sledgehammer_Solver.From_Proof proof;
    val _ = \<^assert> (0 < n andalso n <= 12);
    val _ = \<^assert> (FF_Test.count Phi_Sledgehammer_Solver.From_Proof theory = n);
    val _ = \<^assert> (FF_Test.count Phi_Sledgehammer_Solver.From_Theory theory = 8);
    (*"proof" keeps its form; a text that names a theory fact stands in not_visible*)
    val not_visible = String.isPrefix "(Auto_Sledgehammer.not_visible";
    val _ = \<^assert> (not (not_visible (#text proof)) andalso not_visible (#text theory));
  \<close>
  oops

consts ff_lp :: "nat \<Rightarrow> nat"

locale ff_loc =
  fixes ff_k :: nat
  assumes ff_k_eq: "ff_lp ff_k = 7"

lemma (in ff_loc) "ff_lp ff_k + 1 = 8"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val (result, log, _) =
      FF_Test.staged ctxt FF_Test.no_override (FF_Test.goal ctxt "ff_lp ff_k + 1 = 8");
    val _ = \<^assert> (is_some result);
    val _ = \<^assert> (exists (fn a =>
      exists (fn (n, o') => String.isSuffix "ff_k_eq" n andalso
        o' = Phi_Sledgehammer_Solver.From_Theory) (#facts a)) (FF_Test.ran log));
  \<close>
  oops


subsection \<open>No text twice; the deadline; a goal that shares no constant\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val st = FF_Test.goal ctxt "\<forall>x::nat. \<exists>y. x + y = 2 * y + 1";
  val (_, plain_log, _) = FF_Test.plain ctxt FF_Test.no_override st;
  val (result, log, _) = FF_Test.staged ctxt FF_Test.no_override st;
  val _ = \<^assert> (is_none result);
  val texts = map #text (FF_Test.ran log);
  val _ = \<^assert> (#ended (FF_Test.attempt "proof" log) = Phi_Sledgehammer_Solver.Skipped);
  val _ = \<^assert> (not (has_duplicates (op =) texts));
  val _ = \<^assert> (not (member (op =) texts (#text (hd plain_log))));
\<close>

text \<open>A search that does not end: every attempt runs to its limit.\<close>

lemma
  assumes trans: "\<forall>x y z. R x y \<longrightarrow> R y z \<longrightarrow> R x z" and ab: "R a b"
  shows "R c (d::nat)"
proof -
  ML_val \<open>
    val ctxt = \<^context>;
    val st = FF_Test.goal ctxt "R c (d::nat)";
    val (_, _, wall) = FF_Test.staged ctxt FF_Test.no_override st;
    val _ = \<^assert> (not (FF_Test.within_deadline 1 wall) andalso FF_Test.within_deadline 20 wall);
    (*a call timeout of 1 s*)
    val ctxt1 = Config.put Phi_Sledgehammer_Solver.sledgehammer_params "timeout = 1" ctxt;
    val (_, _, wall1) = FF_Test.staged ctxt1 FF_Test.no_override st;
    val _ = \<^assert> (FF_Test.within_deadline 1 wall1);
    (*a cap of 1 s*)
    val ctxt_cap = Config.put Phi_Sledgehammer_Solver.fastforce_deadline 1.0 ctxt;
    val (_, _, wall_cap) = FF_Test.staged ctxt_cap FF_Test.no_override st;
    val _ = \<^assert> (FF_Test.within_deadline 1 wall_cap);
  \<close>
  oops

text \<open>MePo counts the theory of a fact as one of its constants, so a goal of this theory shares
  that with every fact of it; the goal is stated in a theory of its own.\<close>

ML_val \<open>
  val thy =
    Theory.begin_theory ("FF_Lonely", Position.none) [\<^theory>]
    |> Sign.add_consts [(Binding.name "ff_lonely", \<^typ>\<open>bool\<close>, NoSyn)];
  val ctxt = Proof_Context.init_global thy;
  val (_, log, _) = FF_Test.staged ctxt FF_Test.no_override (FF_Test.goal ctxt "ff_lonely");
  val _ = \<^assert> (forall (fn a => FF_Test.count Phi_Sledgehammer_Solver.From_Theory a = 0) log);
\<close>


subsection \<open>The user's deleted fact is in no text\<close>

axiomatization ff_h :: "nat \<Rightarrow> nat" where ff_h_eq: "ff_h x = x + 3"

ML_val \<open>
  val ctxt = \<^context>;
  val st = FF_Test.goal ctxt "ff_h 1 = 4";
  val (_, log, _) = FF_Test.staged ctxt (FF_Test.override [] ["ff_h_eq"]) st;
  val _ = \<^assert> (not (exists (FF_Test.in_text "ff_h_eq") log));
  (*not deleted, it is in a text*)
  val (_, log, _) = FF_Test.staged ctxt FF_Test.no_override st;
  val _ = \<^assert> (exists (FF_Test.in_text "ff_h_eq") log);
\<close>


section \<open>Test: the method \<open>not_visible\<close>\<close>

text \<open>The attribute \<open>nv_probe k\<close> notes the key \<open>k\<close> where it is applied in a visible context.
  Each test has a key of its own: the blocks of a theory may run at the same time.\<close>

ML \<open>
structure NV_Probe =
struct

val in_sight = Synchronized.var "nv_probe" ([]: string list)

fun note key = Synchronized.change in_sight (insert (op =) key)
fun reset key = Synchronized.change in_sight (remove (op =) key)
fun seen key = member (op =) (Synchronized.value in_sight) key

end
\<close>

attribute_setup nv_probe =
  \<open>Scan.lift Args.name >> (fn key => Thm.rule_attribute [] (fn context => fn th =>
    (if Context_Position.is_visible_generic context then NV_Probe.note key else (); th)))\<close>
  "notes the key where it is applied in sight"

axiomatization nv_Q :: "nat \<Rightarrow> bool" and nv_f :: "nat \<Rightarrow> nat" and nv_c :: nat where
  nv_a: "nv_Q nv_c" and nv_b: "nv_f x = x"

text \<open>In theory text: the facts of the text inside the method are not evaluated in sight; the
  same text without it, and a method after it in a sequence, are.\<close>

lemma nv_hidden: "nv_Q (nv_f nv_c)"
  by (Auto_Sledgehammer.not_visible
    \<open>insert nv_a[nv_probe hidden], fastforce simp: nv_b[nv_probe hidden]\<close>)

lemma nv_shown: "nv_Q (nv_f nv_c)"
  by (insert nv_a[nv_probe shown], fastforce simp: nv_b[nv_probe shown])

lemma nv_after: "nv_Q (nv_f nv_c)"
  by (Auto_Sledgehammer.not_visible \<open>insert nv_a\<close>, simp add: nv_b[nv_probe after])

ML_val \<open>
  (*the proofs above may still run in futures*)
  val _ = Thm.consolidate @{thms nv_hidden nv_shown nv_after};
  val seen = map NV_Probe.seen ["hidden", "shown", "after"];
  val _ = writeln ("hidden, shown, after: " ^ commas (map Bool.toString seen));
  val _ = \<^assert> (seen = [false, true, true]);
\<close>

text \<open>Through \<open>replay_mepo_proof\<close>: the same, and the context handed back is visible.\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val kws = Keyword.no_major_keywords (Thy_Header.get_keywords \<^theory>);
  val limits = {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 30)};
  fun replay text =
    Phi_Sledgehammer_Solver.replay_mepo_proof kws limits 1 text
      (ctxt, Goal.init \<^cprop>\<open>nv_Q (nv_f nv_c)\<close>);
  val (ctxt', _) =
    replay ("(Auto_Sledgehammer.not_visible \<open>insert nv_a[nv_probe replay_hidden], " ^
      "fastforce simp: nv_b[nv_probe replay_hidden]\<close>)");
  val _ =
    replay "(insert nv_a[nv_probe replay_shown], fastforce simp: nv_b[nv_probe replay_shown])";
  val values =
    (NV_Probe.seen "replay_hidden", NV_Probe.seen "replay_shown",
     Context_Position.is_visible ctxt');
  val _ = writeln ("hidden, shown, context handed back visible: " ^ \<^make_string> values);
  val _ = \<^assert> (values = (false, true, true));
\<close>

text \<open>The facts given to the method reach the text inside: \<open>assumption\<close> proves the goal with the
  one fact, and not without it.\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val kws = Keyword.no_major_keywords (Thy_Header.get_keywords \<^theory>);
  val text =
    Parse.read_embedded ctxt kws (Method.parser 0)
      (Input.string "Auto_Sledgehammer.not_visible \<open>assumption\<close>")
    |> fst |> Method.check_text ctxt;
  fun proves facts =
    Method.evaluate_runtime text ctxt facts (ctxt, Goal.init \<^cprop>\<open>nv_Q nv_c\<close>)
    |> Seq.filter_results |> Seq.pull |> is_some;
  val values = (proves @{thms nv_a}, proves []);
  val _ = writeln ("with the fact, without: " ^ \<^make_string> values);
  val _ = \<^assert> (values = (true, false));
\<close>

text \<open>With \<open>once_simprocs\<close> inside.\<close>

lemma "once_f once_a = 7"
  by (Auto_Sledgehammer.not_visible
    \<open>Auto_Sledgehammer.once_simprocs once_loop in \<open>fastforce simp: once_fin\<close>\<close>)


subsection \<open>A plain text keeps its form: the user's added fact is evaluated in sight at a replay\<close>

ML_val \<open>
  val ctxt = \<^context>;
  val st = FF_Test.goal ctxt "nv_Q (nv_f nv_c)";
  val add =
    Parse.read_embedded ctxt (Thy_Header.get_keywords' ctxt) Parse.thms1
      (Input.string "nv_a nv_b[nv_probe plain]");
  val (_, log, _) = FF_Test.plain ctxt {add = add, del = [], only = false} st;
  val {text, times, ...} = FF_Test.attempt "plain" log;
  (*the search evaluates the user's facts in sight, and FF_Test.plain replays the text*)
  val _ = NV_Probe.reset "plain";
  val _ = FF_Test.replays ctxt st (text, times);
  val values = (String.isPrefix "(Auto_Sledgehammer.not_visible" text, NV_Probe.seen "plain");
  val _ = writeln ("stands in not_visible, evaluated in sight: " ^ \<^make_string> values);
  val _ = \<^assert> (values = (false, true));
\<close>


end
