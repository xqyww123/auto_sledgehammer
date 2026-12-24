theory Test_Concept_Preprocessing
  imports Auto_Sledgehammer.Auto_Sledgehammer Concept.Concept
begin

concept 'a marked = point :: 'a + points :: "'a set" + assumes marked_point: "point \<in> points"

axiomatization ready :: bool and valid :: bool and missing :: bool
  and base :: "nat marked" and pair :: "nat marked" and unknown :: "nat marked"
  and blocked :: "nat marked"
where base_intro: "marked base"
  and pair_intro: "ready \<Longrightarrow> valid \<Longrightarrow> marked pair"
  and blocked_intro: "missing \<Longrightarrow> marked blocked"
  and ready_fact: "ready" and valid_fact: "valid"

declare base_intro[concept_intro] pair_intro[concept_intro] blocked_intro[concept_intro]

text \<open>Keep the explicit concept step observable: otherwise simp can solve the
  original goal after inserting the two facts supplied to the backends.\<close>

declare [[concept_fact_solver_in_simp = false]]

ML \<open>
local
  val ctxt = \<^context>;
  val made = Unsynchronized.ref 0;
  fun search c = ignore (Concept_Search.search_with_counts
    {max_distance = NONE, closing = Concept_Search.lookup_only} c \<^prop>\<open>marked base\<close>);
  val outer =
    Concept_Search.count_made_for_tests made ctxt |> Concept.put_slot Concept.New_Table;
  val run = Phi_Sledgehammer_Solver.with_concept_cache;
  val _ = search outer;
  val _ = \<^assert> (!made = 1);
  val twice = run (fn c => fn () => (search c; search c; !made)) outer;
  val _ = \<^assert> (!made = 1 andalso twice () = 2 andalso twice () = 3);
  exception Expected;
  val _ = (run (fn c => fn () => (search c; raise Expected)) outer (); error "exception lost")
    handle Expected => ();
  val _ = \<^assert> (!made = 4);
  val _ = run (fn c => fn () =>
    (search c; run (fn inner => fn () => search inner) c (); search c)) outer ();
  val _ = search outer;
in
  val _ = \<^assert> (!made = 6);
end
\<close>

method_setup search_marked_base = \<open>
  Scan.succeed (fn _ => Method.CONTEXT_METHOD (fn _ => fn (ctxt, st) =>
    (ignore (Concept_Search.search_with_counts
       {max_distance = NONE, closing = Concept_Search.lookup_only} ctxt \<^prop>\<open>marked base\<close>);
     Seq.single (Seq.Result (ctxt, st)))))
\<close> "a concept search in the method's context"

ML \<open>
(*replay_record replays inside a table of its own: each replay makes one, not the caller's*)
local
  val made = Unsynchronized.ref 0;
  val outer =
    Concept_Search.count_made_for_tests made \<^context> |> Concept.put_slot Concept.New_Table;
  fun replay () = Phi_Sledgehammer_Solver.replay_record (outer, Goal.init \<^cprop>\<open>True\<close>)
    (Phi_Proof_Store.times_of_ms (1000, 1000), "(search_marked_base, rule TrueI)");
  val _ = ignore (Concept_Search.search_with_counts
    {max_distance = NONE, closing = Concept_Search.lookup_only} outer \<^prop>\<open>marked base\<close>);
  val _ = \<^assert> (!made = 1);
in
  val _ = \<^assert> (is_some (replay ()) andalso !made = 2 andalso is_some (replay ()) andalso !made = 3);
end
\<close>

ML \<open>
local
  structure Solver = Phi_Sledgehammer_Solver
  val ctxt = Named_Target.theory_init \<^theory>
    (*MePo must not reintroduce the excluded pair_intro as a generated fact.*)
    |> Context.proof_map (Sledgehammer_MePo.add_trigger "concept_fact" (K []))
    |> Config.put Solver.sledgehammer_params "provers = auto, learn = false"
  val kws = Keyword.no_major_keywords (Thy_Header.get_keywords' ctxt)
  val one = \<^prop>\<open>marked base\<close>
  val two = \<^prop>\<open>marked pair\<close>
  val other = \<^prop>\<open>marked unknown\<close>
  val step = "(concept_fact (no_inst))[1]"
  fun check what ok = if ok then () else error ("Failed check: " ^ what)
  fun state prop = Proof.theorem NONE (K I) [[(prop, [])]] ctxt
  fun apply_text text = snd o Solver.eval_prf_str_stat kws 10 NONE text
  fun goals s = Thm.prems_of (#goal (Proof.raw_goal s))
  fun goal prop = Goal.init (Thm.cterm_of ctxt prop)
  fun named name = (Facts.named name, [])
  val overrides = {add = map named ["ready_fact", "valid_fact"],
    del = [named "pair_intro"], only = false}
  val id = "conditional_concept"
  fun run key read st =
    let
      val (future, result) = Solver.auto
        {improved = not read, async_mode = Solver.Sync, fact_override = overrides,
         proof_id = SOME key, timeout = SOME (Time.fromSeconds 5),
         read_store = SOME read, write_store = SOME (not read)} ctxt st
    in (snd (Future.join future), result) end
  fun replay proof =
    let val (_, (_, st)) = Solver.eval_prf_str kws 1
          {thread_cpu = Time.zeroTime, wall = SOME (Time.fromSeconds 15)} proof (ctxt, goal two)
    in check proof (Thm.no_prems st) end
in
  val _ = check "registered predicate" (Auto_Sledgehammer_Concept_Hooks.is_concept_goal ctxt two)
  val _ = check "ordinary goal"
    (not (Auto_Sledgehammer_Concept_Hooks.is_concept_goal ctxt \<^prop>\<open>ready\<close>))
  val _ = check "zero conditions" (null (goals (apply_text step (state one))))
  val _ = check "no plan" (not (can (apply_text step) (state other)))
  val siblings = state \<^prop>\<open>marked pair \<and> marked unknown\<close> |> apply_text "rule conjI"
  val _ = check "two conditions before the untouched sibling"
    (eq_list (op aconv) (goals (apply_text step siblings), [\<^prop>\<open>ready\<close>, \<^prop>\<open>valid\<close>, other]))
  val _ = List.app (fn proof => replay ("(" ^ step ^ ", " ^ proof ^ ")"))
    ["(rule ready_fact)[1], (rule valid_fact)[1]",
     "(smt ready_fact valid_fact)[1], (smt ready_fact valid_fact)[1]",
     "(insert ready_fact, fastforce)[1], (insert valid_fact, fastforce)[1]"]
  val (text, solved) = run id false (goal two)
  val _ = check ("recorded reduction: " ^ text)
    (Thm.no_prems solved andalso String.isSubstring "concept_fact (no_inst)" text)
  val _ = check "stored proof"
    (Option.map snd (Phi_Proof_Store.get_cached_proof \<^theory> id) = SOME text)
  (*With improved search off, a fresh search cannot return the recorded reduction.*)
  val (again, rest) = run id true (#goal (Proof.raw_goal siblings))
  val _ = check "store replay leaves the sibling"
    (again = text andalso eq_list (op aconv) (Thm.prems_of rest, [other]))

  (*Only the split strategy sees the two conjuncts as separate concept goals.*)
  val split = goal \<^prop>\<open>marked pair \<and> marked base\<close>
  val (split_text, result) = run "split_concept" false split
  val _ = check ("post-auto conditions: " ^ split_text)
    (Thm.no_prems result andalso String.isSubstring "concept_fact (no_inst)" split_text)

  fun failure prop =
    (Solver.auto {improved = true, async_mode = Solver.Sync,
       fact_override = Sledgehammer_Fact.no_fact_override, proof_id = NONE,
       timeout = SOME (Time.fromSeconds 5), read_store = SOME false, write_store = SOME false}
       ctxt (goal prop); error "Unexpected proof")
    handle Solver.Auto_Fail reason => reason
  val _ = check "no plan for the original goal"
    (case failure other of Solver.Application_Fails => true | _ => false)
  val _ = check "the reduction really leaves a condition"
    (eq_list (op aconv) (goals (apply_text step (state \<^prop>\<open>marked blocked\<close>)),
      [\<^prop>\<open>missing\<close>]))
  val _ = check "report the split goal, not the failed condition"
    (case failure \<^prop>\<open>marked blocked \<and> marked base\<close> of
      Solver.Subgoal_Fail t => t aconv \<^term>\<open>marked blocked\<close>
    | _ => false)
end
\<close>

end
