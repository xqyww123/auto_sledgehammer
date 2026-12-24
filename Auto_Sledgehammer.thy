theory Auto_Sledgehammer
  imports HOL.Sledgehammer Performant_Isabelle_HOL.SSymb
begin
(*declare [[ML_debugger, ML_print_depth = 1000, ML_exception_debugger]]*)
named_theorems \<phi>sledgehammer_simps \<open>Simplification rules used before applying slegehammer automation\<close>

text \<open>\<open>NO_SIMP\<close> stops the simplifier from descending into the term it wraps. One constant
  serves both levels: an occurrence under \<open>Trueprop\<close> is object-level, one at the top of a
  \<^typ>\<open>prop\<close> is meta-level. They are told apart by position, never by name.\<close>

definition NO_SIMP where \<open>NO_SIMP (X::'a::{}) \<equiv> X\<close>

lemma NO_SIMP_cong[cong]: \<open>NO_SIMP (X::'a::{}) \<equiv> NO_SIMP X\<close> .
  \<comment> \<open>The sort annotation is load-bearing. Without it \<open>X\<close> takes HOL's default sort, this rule
      stops matching meta-level instances, and nothing reports it -- the tag just quietly
      stops protecting them.\<close>

lemma NO_SIMP_I : \<open>P \<Longrightarrow> NO_SIMP P\<close> unfolding NO_SIMP_def .
lemma NO_SIMP_I': \<open>PROP P \<Longrightarrow> PROP NO_SIMP P\<close> unfolding NO_SIMP_def .

ML_file \<open>library/helpers0.ML\<close>
ML_file \<open>library/Hasher.ML\<close>
ML_file \<open>library/cache_file.ML\<close>
ML_file \<open>library/split.ML\<close>
ML_file \<open>library/looping_simp.ML\<close>
ML_file \<open>library/pre_simproc.ML\<close>

lemma strip_Trueprop_eq: \<open>(Trueprop P \<equiv> Trueprop Q) \<Longrightarrow> P \<equiv> Q\<close>
unfolding atomize_eq
proof rule
  assume A: \<open>Trueprop P \<equiv> Trueprop Q\<close>
     and B: P
  from B[unfolded A]
  show "Q" .
next
  assume A: \<open>Trueprop P \<equiv> Trueprop Q\<close>
     and B: Q
  show "P"
    unfolding A
    using B .
qed

ML_file \<open>library/ground_eval.ML\<close>

ML \<open>
structure Auto_Sledgehammer_Concept_Hooks =
struct
  val fresh_cache =
    @{optional_feature Concept.fresh_cache :: \<open>Proof.context -> Proof.context\<close>}
      (Context.the_global_context ()) |> the_default I;
  val is_concept_goal =
    @{optional_feature Concept.is_concept_prop :: \<open>Proof.context -> term -> bool\<close>}
      (Context.the_global_context ()) |> the_default (K (K false));
end;
\<close>

ML_file \<open>library/sledgehammer_solver.ML\<close>

text \<open>\<open>stored_proof\<close> and \<open>stored_proof id\<close> replay the proof this theory's store holds for
  the goal: under the id given, else the hex of the hash of all subgoals, then by that hash.
  Whatever \<open>enable_proof_store\<close> says, it never searches and never writes.  A state with no
  subgoals, on which Isar runs every named method once, is answered unchanged before any lookup.\<close>

method_setup stored_proof = \<open>
  Scan.lift (Scan.option Parse.name) >> (fn id => fn _ =>
    Method.CONTEXT_METHOD (fn _ => fn (ctxt, st) =>
      if Thm.no_prems st then Seq.single (Seq.Result (ctxt, st))
      else
        let val hash = Hasher.all_goals (ctxt, st)
         in case Phi_Proof_Store.lookup_cached_proof
                   {id = the_default (Hasher.hex hash) id, hash = SOME hash,
                    access = Phi_Proof_Store.Read_Only}
                   Phi_Sledgehammer_Solver.replay_record (ctxt, st) of
              (SOME (_, cs), _) => Seq.single (Seq.Result cs)
            | (NONE, _) => Seq.empty
        end))
\<close> "replay the proof that the proof store holds for the goal"


(*
lemma \<open>False\<close>
   apply auto_sledg ehammer
 
ML \<open>Proof_Context.facts_of\<close>
ML \<open>Facts.dest_static\<close>
ML \<open>Options.default_int \<^system_option>\<open>sledgehammer_timeout\<close>\<close>

declare [[fast_mepo_max_facts = 10]]
lemma \<open>x + y = z\<close> if "x = (1::nat)" and "y = 2" and "z = 3" and "True" and "x = y"
  by fast_mepo
 
              
lemma \<open>a + b = c\<close> if "a = (2::int)" and "b = 3" and "c = 5"
  by (fast_mepo 1)
*)


end
