theory Paw_Quotient
  imports Minor_PCIR "MIS_Cover.MIS_Paw"
begin

text \<open>
  The Paw graph in "Configuration Quotients for Graph Coloring": the numbers of reachable
  states of Atomic PCIR (16) and Quotient PCIR (8) in Figure 1, and Remark 3.4 (PCIR and
  Atomic PCIR have the same commit sequences, but are not weakly bisimilar).
\<close>

context fixed_graph
begin

section \<open>Atomic states are the reachable configurations with no class under construction\<close>

lemma ReachA_roots:
  "ReachA = (\<lambda>(P, R, I, C). (P, R)) ` {c \<in> ReachG. (case c of (P, R, I, C) \<Rightarrow> I = {})}"
proof (rule set_eqI)
  fix x :: "'a astate"
  obtain P R where x: "x = (P, R)" by (cases x) auto
  show "x \<in> ReachA \<longleftrightarrow> x \<in> (\<lambda>(P, R, I, C). (P, R)) ` {c \<in> ReachG. (case c of (P, R, I, C) \<Rightarrow> I = {})}"
  proof
    assume "x \<in> ReachA"
    then have r: "rmis R" and P: "P = pool R" unfolding x reachA_iff by simp_all
    have "(pool R, R, {}, pool R) \<in> ReachG"
      using phase_root_reachable[OF r] unfolding ReachG_def by simp
    then have "(P, R, {}, P) \<in> {c \<in> ReachG. (case c of (P, R, I, C) \<Rightarrow> I = {})}" using P by simp
    then show "x \<in> (\<lambda>(P, R, I, C). (P, R)) ` {c \<in> ReachG. (case c of (P, R, I, C) \<Rightarrow> I = {})}"
      unfolding x by (rule rev_image_eqI) simp
  next
    assume "x \<in> (\<lambda>(P, R, I, C). (P, R)) ` {c \<in> ReachG. (case c of (P, R, I, C) \<Rightarrow> I = {})}"
    then obtain P' R' I C where c: "(P', R', I, C) \<in> ReachG" and I: "I = {}" and e: "(P, R) = (P', R')"
      unfolding x by auto
    have r: "rmis R'" by (rule reachable_has_rmis[OF c])
    have wf: "well_formed (P', R', I, C)" by (rule reachable_well_formed[OF c])
    have "P' = V - \<Union> (set R')" using wf unfolding well_formed_def by (simp only: prod.case)
    then have "P' = pool R'" unfolding pool_def .
    then show "x \<in> ReachA" unfolding x reachA_iff using r e by simp
  qed
qed

section \<open>Weak bisimulation between PCIR and Atomic PCIR\<close>

text \<open>Add steps of PCIR are internal; a Commit step is labeled by the committed class.
  Atomic PCIR has no internal steps, so a weak internal move of an atomic state leaves it
  unchanged, and its weak M-move is a single M-step.\<close>

definition ctau :: "'a config \<Rightarrow> 'a config \<Rightarrow> bool" where
  "ctau c c' \<longleftrightarrow> c \<rightarrow>G c' \<and> fst (snd c') = fst (snd c)"

definition ccom :: "'a config \<Rightarrow> 'a set \<Rightarrow> 'a config \<Rightarrow> bool" where
  "ccom c M c' \<longleftrightarrow> c \<rightarrow>G c' \<and> fst (snd c') = fst (snd c) @ [M]"

definition weak_bisim :: "('a config \<times> 'a astate) set \<Rightarrow> bool" where
  "weak_bisim B \<longleftrightarrow> (\<forall>c x. (c, x) \<in> B \<longrightarrow>
     (\<forall>c'. ctau c c' \<longrightarrow> (c', x) \<in> B) \<and>
     (\<forall>M c'. ccom c M c' \<longrightarrow> (\<exists>x'. astep x M x' \<and> (c', x') \<in> B)) \<and>
     (\<forall>M x'. astep x M x' \<longrightarrow>
        (\<exists>c1 c2 c'. ctau\<^sup>*\<^sup>* c c1 \<and> ccom c1 M c2 \<and> ctau\<^sup>*\<^sup>* c2 c' \<and> (c', x') \<in> B)))"

lemma ctau_iff: "ctau c c' \<longleftrightarrow> c \<rightarrow>G c' \<and> fst (snd c') = fst (snd c)"
  by (simp add: ctau_def)

lemma A0_astep_iff: "astep A0 M x' \<longleftrightarrow> V \<noteq> {} \<and> M \<in> MIS_P V \<and> x' = (V - M, [M])"
  by (simp add: A0_def astep_iff)

lemma ReachQ_fst: "ReachQ = fst ` ReachA"
  by (simp add: ReachQ_def)

lemma stuck_no_weak_commit:
  assumes stuck: "\<And>c'. \<not> c \<rightarrow>G c'"
  shows "\<not> (ctau\<^sup>*\<^sup>* c c1 \<and> ccom c1 M c2)"
proof
  assume h: "ctau\<^sup>*\<^sup>* c c1 \<and> ccom c1 M c2"
  have "c1 = c" using h
  proof -
    from h have "ctau\<^sup>*\<^sup>* c c1" by simp
    then show "c1 = c"
    proof (cases rule: converse_rtranclpE)
      case base
      then show ?thesis by simp
    next
      case (step y)
      then show ?thesis using stuck unfolding ctau_def by blast
    qed
  qed
  then show False using h stuck unfolding ccom_def by blast
qed

theorem dead_end_not_bisimilar:
  assumes tau: "ctau \<Gamma>0 d" and stuck: "\<And>c'. \<not> d \<rightarrow>G c'" and com: "astep A0 M x'"
  shows "\<not> (\<exists>B. weak_bisim B \<and> (\<Gamma>0, A0) \<in> B)"
proof
  assume "\<exists>B. weak_bisim B \<and> (\<Gamma>0, A0) \<in> B"
  then obtain B where wb: "weak_bisim B" and init: "(\<Gamma>0, A0) \<in> B" by blast
  have "(d, A0) \<in> B" using wb init tau unfolding weak_bisim_def by blast
  then obtain c1 c2 c' where "ctau\<^sup>*\<^sup>* d c1" "ccom c1 M c2"
    using wb com unfolding weak_bisim_def by blast
  then show False using stuck_no_weak_commit[OF stuck] by blast
qed

end

section \<open>The Paw graph\<close>

text \<open>MIS_Paw interprets the PCIR locale for the Paw graph as Paw.  The notions defined
  in this session are not visible through that interpretation, so they are written with
  their global names, e.g. fixed_graph.astep Paw_V Paw_E.\<close>

definition Paw_dead :: "nat config" where
  "Paw_dead = (Paw_V, [], {3}, {})"

lemma Paw_dead_succ: "Paw_dead \<in> set (Paw_succs Paw_initial)"
  by eval

lemma Paw_dead_no_succ: "Paw_succs Paw_dead = []"
  by eval

lemma Paw_wf0: "Paw.well_formed Paw_initial"
  unfolding Paw_initial_eq by (rule Paw.well_formed_\<Gamma>0)

lemma Paw_step_dead: "Paw.step Paw.\<Gamma>0 Paw_dead"
  using Paw_succs_step[OF Paw_wf0] Paw_dead_succ Paw_initial_eq by simp

lemma Paw_dead_stuck: "\<not> Paw.step Paw_dead c'"
proof -
  have "Paw_dead \<in> Paw.ReachG"
    using Paw_step_dead unfolding Paw.ReachG_def by (simp add: r_into_rtranclp)
  then have wf: "Paw.well_formed Paw_dead" by (rule Paw.reachable_well_formed)
  show ?thesis using Paw_succs_step[OF wf] Paw_dead_no_succ by simp
qed

lemma Paw_mis2: "{2} \<in> Paw.MIS_P Paw_V"
  unfolding Paw.MIS_P_def Paw.is_maximal_indep_def Paw.is_indep_def
  by (auto simp: Paw_V_def Paw_E_def)

lemma Paw_A0_commit: "(fixed_graph.astep Paw_V Paw_E) (fixed_graph.A0 Paw_V) {2} (Paw_V - {2}, [{2}])"
proof -
  have "Paw_V \<noteq> {}" by (simp add: Paw_V_def)
  then show ?thesis using fixed_graph.A0_astep_iff[OF Paw.fixed_graph_axioms] Paw_mis2 by simp
qed

theorem Paw_not_weakly_bisimilar: "\<not> (\<exists>B. (fixed_graph.weak_bisim Paw_V Paw_E) B \<and> (Paw.\<Gamma>0, (fixed_graph.A0 Paw_V)) \<in> B)"
proof (rule fixed_graph.dead_end_not_bisimilar[OF Paw.fixed_graph_axioms])
  show "(fixed_graph.ctau Paw_V Paw_E) Paw.\<Gamma>0 Paw_dead"
    using fixed_graph.ctau_iff[OF Paw.fixed_graph_axioms] Paw_step_dead by (simp add: Paw_dead_def Paw.\<Gamma>0_def)
  show "\<And>c'. \<not> Paw.step Paw_dead c'" by (rule Paw_dead_stuck)
  show "(fixed_graph.astep Paw_V Paw_E) (fixed_graph.A0 Paw_V) {2} (Paw_V - {2}, [{2}])" by (rule Paw_A0_commit)
qed

text \<open>The other half of Remark 3.4, that the commit sequences agree, is
  @{thm [source] fixed_graph.same_commit_sequences}; that every nonterminal atomic state can
  commit is @{thm [source] fixed_graph.reachA_no_dead_end}.\<close>

section \<open>Figure 1: 16 atomic states and 8 quotient states\<close>

definition Paw_root :: "nat config \<Rightarrow> bool" where
  "Paw_root c = (case c of (P, R, I, C) \<Rightarrow> I = {})"

definition Paw_astates :: "nat astate list" where
  "Paw_astates = map (\<lambda>(P, R, I, C). (P, R)) (filter Paw_root Paw_reach_list)"

lemma Paw_ReachA_eq: "(fixed_graph.ReachA Paw_V Paw_E) = set Paw_astates"
  unfolding fixed_graph.ReachA_roots[OF Paw.fixed_graph_axioms] Paw_astates_def Paw_ReachG_eq Paw_root_def by auto

theorem Paw_card_ReachA: "card (fixed_graph.ReachA Paw_V Paw_E) = 16"
proof -
  have "card (set Paw_astates) = length (remdups Paw_astates)" by (rule card_set)
  also have "\<dots> = 16" by eval
  finally show ?thesis unfolding Paw_ReachA_eq .
qed

theorem Paw_card_ReachQ: "card (fixed_graph.ReachQ Paw_V Paw_E) = 8"
proof -
  have "(fixed_graph.ReachQ Paw_V Paw_E) = set (map fst Paw_astates)"
    using fixed_graph.ReachQ_fst[OF Paw.fixed_graph_axioms] Paw_ReachA_eq by simp
  moreover have "card (set (map fst Paw_astates)) = length (remdups (map fst Paw_astates))"
    by (rule card_set)
  moreover have "length (remdups (map fst Paw_astates)) = 8" by eval
  ultimately show ?thesis by simp
qed

end
