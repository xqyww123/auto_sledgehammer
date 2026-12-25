theory Test_Fast_Mepo_Trigger
  imports Auto_Sledgehammer.Auto_Sledgehammer
begin

text \<open>
  Needs Isabelle with the Sledgehammer fact trigger patch at Isabelle2026/sledgehammer_fact_trigger
  cb819e9 or later (\<open>Sledgehammer_MePo.add_trigger\<close>, a candidate with its theorem and the field
  \<open>apart\<close>).
  \<open>fast_mepo\<close> calls MePo even when the proof has no local facts, so a fact trigger can offer a fact.
\<close>

declare [[enable_proof_store = false]]

consts g :: "nat \<Rightarrow> nat"
axiomatization where g_eq: "g x = x + 1"

setup \<open>
  Context.theory_map (Sledgehammer_MePo.add_trigger "test" (fn {hyp_ts, concl_t, ...} =>
    if exists Term.is_open (concl_t :: hyp_ts) then []
    else [{name = K "g_eq", thm = Lazy.value @{thm g_eq}, prop = Thm.prop_of @{thm g_eq},
      stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.General), apart = NONE}]))
\<close>

text \<open>\<open>g_eq\<close> is no simp rule, so \<open>fastforce\<close> has it only from the trigger.\<close>

lemma "g 2 = 3"
  by (tactic \<open>Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 5) \<^context> 1\<close>)

text \<open>The trigger needs the parameter in both the premise and the conclusion.\<close>
lemma "\<And>x::nat. 0 < x \<Longrightarrow> g x = Suc x"
  by (tactic \<open>Phi_Sledgehammer_Solver.fast_mepo_tac (Time.fromSeconds 5) \<^context> 1\<close>)


section \<open>The fastforce branch and fact triggers\<close>

text \<open>A trigger's instance of a rule has the role of the rule, by its name hint: \<open>g_intro\<close> is an
  intro rule by its name, and \<open>g_intro[of 2]\<close> by the name that a text writes is not.  The
  attribute \<open>of\<close> drops the name hint, so the trigger puts the rule's back.\<close>

axiomatization gP :: "nat \<Rightarrow> bool" where g_intro: "gP x \<Longrightarrow> gP (Suc x)"
axiomatization where g_eq2: "g x = Suc x"

ML \<open>val ff_probe_in_sight = Unsynchronized.ref false\<close>

attribute_setup ff_probe =
  \<open>Scan.succeed (Thm.rule_attribute [] (fn context => fn th =>
    (if Context_Position.is_visible_generic context then ff_probe_in_sight := true else (); th)))\<close>
  "records whether it is applied in sight"

text \<open>A candidate kept apart, whose name holds the probe, and the instance of \<open>g_intro\<close>.\<close>

setup \<open>
  Context.theory_map (Sledgehammer_MePo.add_trigger "test_apart" (fn _ =>
    [{name = K "g_eq2[ff_probe]", thm = Lazy.value @{thm g_eq2}, prop = Thm.prop_of @{thm g_eq2},
      stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.General),
      apart = SOME {theory = "Nat", order = 0}},
     {name = K "g_intro[of 2]",
      thm = Lazy.value (Thm.put_name_hint (Thm.get_name_hint @{thm g_intro}) @{thm g_intro[of 2]}),
      prop = Thm.prop_of @{thm g_intro[of 2]},
      stature = (ATP_Problem_Generate.Global, ATP_Problem_Generate.General), apart = NONE}]))
\<close>

ML_val \<open>
  val ctxt = \<^context>;
  fun goal s = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt s));
  val _ = \<^assert> (not (Thm.has_name_hint @{thm g_intro[of 2]}));
  val (_, prf, _) =
    Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 8 [] [] [] ctxt 1
      (goal "gP 2 \<Longrightarrow> gP (Suc 2)");
  val _ = writeln prf;
  val _ = \<^assert> (String.isSubstring "intro: g_intro[of 2]" prf);
  (*a fact that MePo returns and that is not of its pool is a fact trigger's, a selected fact*)
  val _ = \<^assert> (String.isPrefix "(Auto_Sledgehammer.not_visible" prf);
\<close>

text \<open>A trigger's fact whose statement is that of a fact of the pool is still a trigger's: it
  does not have the pool's name.  The triggers' other facts are deleted, so only it can make the
  text stand in \<open>not_visible\<close>.\<close>

lemma "g 5 = 6"
proof -
  note h = g_eq2
  ML_val \<open>
    val ctxt = \<^context>;
    val (_, prf, _) =
      Phi_Sledgehammer_Solver.run_mepo_and_render (Time.fromSeconds 10) 8
        (Phi_Sledgehammer_Solver.facts_as_mepo_lazy_facts true ctxt) []
        [("g_eq", @{thm g_eq}), ("g_intro[of 2]", @{thm g_intro[of 2]})] ctxt 1
        (Goal.init \<^cprop>\<open>g 5 = 6\<close>);
    val _ = \<^assert> (String.isSubstring "g_eq2[ff_probe]" prf andalso
      String.isPrefix "(Auto_Sledgehammer.not_visible" prf);
  \<close>
  oops

ML_val \<open>
  structure S = Phi_Sledgehammer_Solver;
  val ctxt = \<^context>;
  val st = Goal.init (Thm.cterm_of ctxt (Syntax.read_prop ctxt "g 5 = 7"));
  fun log override ctxt = #2 (S.staged_fastforce override ctxt 1 st);
  fun in_text name ({facts, ...}: S.fastforce_attempt) = exists (fn (n, _) => n = name) facts;
  fun show log =
    List.app (fn {name, text, ...} : S.fastforce_attempt => writeln ("[ff] " ^ name ^ ": " ^ text))
      log;
  fun replay text st =
    S.replay_mepo_proof (Keyword.no_major_keywords (Thy_Header.get_keywords \<^theory>))
      {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 30)} 1 text (\<^context>, st);
  val log1 = log Sledgehammer_Fact.no_fact_override ctxt;
  val _ = show log1;
  (*the kept-apart candidate reaches a theory text*)
  val _ = \<^assert> (exists (fn a => String.isPrefix "theory" (#name a) andalso
    #ended a <> S.Skipped andalso in_text "g_eq2[ff_probe]" a) log1);
  (*the attempts failed, and none evaluated a fact in sight*)
  val _ = \<^assert> (forall (fn a => #ended a <> S.Proved) log1);
  val _ = \<^assert> (not (! ff_probe_in_sight));
  (*a replay is in sight: it evaluates the fact*)
  val _ = replay "(simp add: g_eq2[ff_probe])" (Goal.init \<^cprop>\<open>g 5 = 6\<close>);
  val _ = \<^assert> (! ff_probe_in_sight);
  (*with option 0, no text has it*)
  val log0 =
    log Sledgehammer_Fact.no_fact_override (Config.put Sledgehammer_MePo.max_apart 0 ctxt);
  val _ = show log0;
  val _ = \<^assert> (not (exists (in_text "g_eq2[ff_probe]") log0));
  (*with the user's override deleting g_eq2, no text has it*)
  val logd = log {add = [], del = [(Facts.named "g_eq2", [])], only = false} ctxt;
  val _ = show logd;
  val _ = \<^assert> (not (exists (in_text "g_eq2[ff_probe]") logd));
  (*a goal that the triggers' facts prove: the text stands in not_visible, so neither the attempt
    nor a replay in sight evaluates the fact in sight; the same text without the method does*)
  val st6 = Goal.init \<^cprop>\<open>g 5 = 6\<close>;
  val _ = ff_probe_in_sight := false;
  val (result, log6) = S.staged_fastforce Sledgehammer_Fact.no_fact_override ctxt 1 st6;
  val _ = show log6;
  val text = #1 (the result);
  val proving = the (find_first (fn a => #ended a = S.Proved) log6);
  val _ = \<^assert> (in_text "g_eq2[ff_probe]" proving andalso
    String.isPrefix "(Auto_Sledgehammer.not_visible" text);
  val after_attempt = ! ff_probe_in_sight;
  val _ = replay text st6;
  val after_replay = ! ff_probe_in_sight;
  val _ = ff_probe_in_sight := false;
  val method = "(Auto_Sledgehammer.not_visible \<open>";
  val without = "(" ^ unsuffix "\<close>)" (unprefix method text) ^ ")";
  val _ = replay without st6;
  val values = (after_attempt, after_replay, ! ff_probe_in_sight);
  val _ =
    writeln ("after the attempt, after a replay, without the method: " ^ \<^make_string> values);
  val _ = \<^assert> (values = (false, false, true));
\<close>

end
