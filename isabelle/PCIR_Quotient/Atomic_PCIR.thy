theory Atomic_PCIR
  imports MIS_Cover.MIS_Reachability Quotient_Principle
begin

text \<open>
  Section 3 of "Configuration Quotients for Graph Coloring": Atomic PCIR, the
  contraction of classical PCIR in which a whole maximal independent set is committed
  in one step.  States are pairs (P, R).
\<close>

type_synonym 'b astate = "'b set \<times> 'b set list"

context fixed_graph
begin

section \<open>The system T_A\<close>

inductive astep :: "'a astate \<Rightarrow> 'a set \<Rightarrow> 'a astate \<Rightarrow> bool" where
  atomic_commit: "\<lbrakk> P \<noteq> {}; M \<in> MIS_P P \<rbrakk> \<Longrightarrow> astep (P, R) M (P - M, R @ [M])"

definition aterminal :: "'a astate \<Rightarrow> bool" where
  "aterminal x \<longleftrightarrow> fst x = {}"

definition A0 :: "'a astate" where
  "A0 = (V, [])"

definition ReachA :: "'a astate set" where
  "ReachA = {x. (\<lambda>x y. \<exists>M. astep x M y)\<^sup>*\<^sup>* A0 x}"

text \<open>Without the premise @{term "P \<noteq> {}"} a terminal state could commit the empty set
  forever, since the empty set is the only MIS of the empty graph.\<close>

lemma MIS_P_empty: "MIS_P {} = {{}}"
  unfolding MIS_P_def is_maximal_indep_def is_indep_def by auto

lemma MIS_P_subset: "M \<in> MIS_P P \<Longrightarrow> M \<subseteq> P"
  unfolding MIS_P_def by blast

lemma MIS_P_max: "M \<in> MIS_P P \<Longrightarrow> is_maximal_indep P M"
  unfolding MIS_P_def by blast

lemma MIS_P_nonempty: "P \<noteq> {} \<Longrightarrow> M \<in> MIS_P P \<Longrightarrow> M \<noteq> {}"
  using maximal_indep_nonempty MIS_P_max by blast

lemma MIS_P_exists:
  assumes "P \<subseteq> V"
  shows "\<exists>M. M \<in> MIS_P P"
  using independent_set_extension[OF assms, of "{}"] unfolding is_indep_def by auto

lemma astep_elim:
  assumes "astep x M y"
  obtains P R where "x = (P, R)" "y = (P - M, R @ [M])" "P \<noteq> {}" "M \<in> MIS_P P"
  using assms by (cases rule: astep.cases) auto

lemma astep_iff: "astep (P, R) M y \<longleftrightarrow> P \<noteq> {} \<and> M \<in> MIS_P P \<and> y = (P - M, R @ [M])"
  by (auto elim: astep.cases intro: astep.intros)

section \<open>Theorem 3.2: reachable states\<close>

lemma reachA_imp_rmis:
  assumes "(\<lambda>x y. \<exists>M. astep x M y)\<^sup>*\<^sup>* A0 x"
  shows "rmis (snd x) \<and> fst x = pool (snd x)"
  using assms
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (simp add: A0_def rmis_nil pool_nil)
next
  case (step y z)
  then obtain M P R where y: "y = (P, R)" and z: "z = (P - M, R @ [M])"
    and ne: "P \<noteq> {}" and M: "M \<in> MIS_P P"
    by (blast elim: astep_elim)
  from step.IH y have r: "rmis R" and p: "P = pool R" by auto
  have "rmis (R @ [M])"
    using r ne M p by (auto intro: rmis_snoc simp: MIS_P_def)
  moreover have "P - M = pool (R @ [M])" using p by (simp add: pool_snoc)
  ultimately show ?case using z by simp
qed

lemma rmis_imp_reachA:
  assumes "rmis R"
  shows "(\<lambda>x y. \<exists>M. astep x M y)\<^sup>*\<^sup>* A0 (pool R, R)"
  using assms
proof (induction rule: rmis.induct)
  case rmis_nil
  then show ?case by (simp add: A0_def pool_nil)
next
  case (rmis_snoc R M)
  have "astep (pool R, R) M (pool R - M, R @ [M])"
    using rmis_snoc.hyps(2,3) by (auto intro!: astep.intros simp: MIS_P_def is_maximal_indep_def)
  then have "astep (pool R, R) M (pool (R @ [M]), R @ [M])" by (simp add: pool_snoc)
  with rmis_snoc.IH show ?case by (blast intro: rtranclp.rtrancl_into_rtrancl)
qed

theorem reachA_iff: "(P, R) \<in> ReachA \<longleftrightarrow> rmis R \<and> P = pool R"
  unfolding ReachA_def using reachA_imp_rmis rmis_imp_reachA by fastforce

lemma ReachA_eq: "ReachA = (\<lambda>R. (pool R, R)) ` rmis_sequences"
  using reachA_iff unfolding rmis_sequences_def by auto

lemma reachA_pool_subset: "x \<in> ReachA \<Longrightarrow> fst x \<subseteq> V"
  using reachA_iff pool_subset_V by (cases x) auto

text \<open>The map @{term "\<lambda>R. (pool R, R)"} is a bijection from RMIS sequences onto
  reachable states, so there is exactly one reachable state per RMIS sequence.\<close>

theorem reachA_bij: "bij_betw (\<lambda>R. (pool R, R)) rmis_sequences ReachA"
  unfolding bij_betw_def inj_on_def by (auto simp: ReachA_eq)

corollary card_ReachA: "card ReachA = card rmis_sequences"
  using bij_betw_same_card[OF reachA_bij] by simp

lemma finite_ReachA: "finite ReachA"
  using ReachA_eq finite_rmis_sequences by simp

lemma A0_in_ReachA: "A0 \<in> ReachA"
  unfolding ReachA_def by simp

lemma ReachA_closed: "closed astep ReachA"
  unfolding closed_def ReachA_def by (auto intro: rtranclp.rtrancl_into_rtrancl)

text \<open>Tree structure.  Every state has at most one predecessor, the root has none, and
  each step lengthens the history by one, so the reachable states form a rooted tree.\<close>

theorem astep_unique_pred:
  assumes "astep x M y" "astep x' M' y"
  shows "x = x' \<and> M = M'"
proof -
  obtain P R where x: "x = (P, R)" and y: "y = (P - M, R @ [M])" and M: "M \<in> MIS_P P"
    using assms(1) by (blast elim: astep_elim)
  obtain P' R' where x': "x' = (P', R')" and y': "y = (P' - M', R' @ [M'])" and M': "M' \<in> MIS_P P'"
    using assms(2) by (blast elim: astep_elim)
  from y y' have RR: "R = R'" and MM: "M = M'" and PP: "P - M = P' - M'" by auto
  have "P = (P - M) \<union> M" using MIS_P_subset[OF M] by blast
  also have "\<dots> = (P' - M') \<union> M'" using PP MM by simp
  also have "\<dots> = P'" using MIS_P_subset[OF M'] by blast
  finally show ?thesis using x x' RR MM by simp
qed

theorem A0_no_pred: "\<not> astep x M A0"
  unfolding A0_def by (auto elim: astep_elim)

lemma astep_length: "astep (P, R) M (P', R') \<Longrightarrow> length R' = Suc (length R)"
  by (auto elim: astep.cases)

lemma astep_pool_shrinks:
  assumes "astep (P, R) M (P', R')" "P \<subseteq> V"
  shows "P' \<subset> P \<and> card P' < card P"
proof -
  from assms(1) have ne: "P \<noteq> {}" and M: "M \<in> MIS_P P" and P': "P' = P - M"
    by (auto elim: astep.cases)
  have "M \<noteq> {}" by (rule MIS_P_nonempty[OF ne M])
  then have "P' \<subset> P" using MIS_P_subset[OF M] P' by blast
  moreover have "finite P" using assms(2) finite_V finite_subset by blast
  ultimately show ?thesis by (simp add: psubset_card_mono)
qed

text \<open>Depth: a reachable history has at most n classes.\<close>

lemma rmis_length_bound: "rmis R \<Longrightarrow> length R + card (pool R) \<le> card V"
proof (induction rule: rmis.induct)
  case rmis_nil
  then show ?case by (simp add: pool_nil)
next
  case (rmis_snoc R M)
  have M: "M \<in> MIS_P (pool R)" using rmis_snoc.hyps(3) unfolding MIS_P_def is_maximal_indep_def
    by blast
  have "astep (pool R, R) M (pool R - M, R @ [M])"
    using rmis_snoc.hyps(2) M by (rule astep.intros)
  then have "card (pool R - M) < card (pool R)"
    using astep_pool_shrinks pool_subset_V by blast
  then show ?case using rmis_snoc.IH by (simp add: pool_snoc)
qed

theorem reachA_depth: "(P, R) \<in> ReachA \<Longrightarrow> length R \<le> card V"
  using reachA_iff rmis_length_bound by fastforce

text \<open>No dead ends: every reachable non-terminal state has a successor.\<close>

theorem reachA_no_dead_end:
  assumes "x \<in> ReachA" "\<not> aterminal x"
  shows "\<exists>M y. astep x M y"
proof -
  obtain P R where x: "x = (P, R)" by (cases x)
  have PV: "P \<subseteq> V" using reachA_pool_subset[OF assms(1)] x by simp
  obtain M where "M \<in> MIS_P P" using MIS_P_exists[OF PV] by blast
  moreover have "P \<noteq> {}" using assms(2) x by (simp add: aterminal_def)
  ultimately show ?thesis using x by (blast intro: astep.intros)
qed

section \<open>Theorem 3.3: contraction\<close>

text \<open>Commit traces of classical PCIR: the classes committed along a path of
  @{term step}.  Add steps are internal; a commit step is labelled by its class.\<close>

inductive ctrace :: "'a config \<Rightarrow> 'a set list \<Rightarrow> 'a config \<Rightarrow> bool" where
  ctrace_refl: "ctrace \<Gamma> [] \<Gamma>"
| ctrace_add: "\<lbrakk> ctrace \<Gamma> Ms (P, R, I, C); v \<in> C \<rbrakk>
     \<Longrightarrow> ctrace \<Gamma> Ms (P, R, I \<union> {v}, candidate_set P (I \<union> {v}))"
| ctrace_commit: "\<lbrakk> ctrace \<Gamma> Ms (P, R, I, C); C = {}; I \<noteq> {}; is_maximal_indep P I \<rbrakk>
     \<Longrightarrow> ctrace \<Gamma> (Ms @ [I]) (P - I, R @ [I], {}, P - I)"

definition hist :: "'a config \<Rightarrow> 'a set list" where
  "hist \<Gamma> = fst (snd \<Gamma>)"

lemma ctrace_reach: "ctrace \<Gamma> Ms \<Gamma>' \<Longrightarrow> \<Gamma> \<rightarrow>G* \<Gamma>'"
proof (induction rule: ctrace.induct)
  case (ctrace_refl \<Gamma>)
  then show ?case by simp
next
  case (ctrace_add \<Gamma> Ms P R I C v)
  have "(P, R, I, C) \<rightarrow>G (P, R, I \<union> {v}, candidate_set P (I \<union> {v}))"
    using ctrace_add.hyps(2) by (rule step.Add) (rule refl)
  with ctrace_add.IH show ?case by (rule rtranclp.rtrancl_into_rtrancl)
next
  case (ctrace_commit \<Gamma> Ms P R I C)
  have "(P, R, I, C) \<rightarrow>G (P - I, R @ [I], {}, P - I)"
    using ctrace_commit.hyps(2,3,4) by (rule step.Commit)
  with ctrace_commit.IH show ?case by (rule rtranclp.rtrancl_into_rtrancl)
qed

lemma ctrace_hist: "ctrace \<Gamma> Ms \<Gamma>' \<Longrightarrow> hist \<Gamma>' = hist \<Gamma> @ Ms"
  by (induction rule: ctrace.induct) (auto simp: hist_def)

lemma reach_ctrace: "\<Gamma> \<rightarrow>G* \<Gamma>' \<Longrightarrow> \<exists>Ms. ctrace \<Gamma> Ms \<Gamma>'"
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (blast intro: ctrace_refl)
next
  case (step y z)
  then obtain Ms where tr: "ctrace \<Gamma> Ms y" by blast
  from step.hyps(2) show ?case
  proof (cases rule: step.cases)
    case (Add v C P R I)
    then show ?thesis using tr by (blast intro: ctrace_add)
  next
    case (Commit C I P R)
    then show ?thesis using tr by (blast intro: ctrace_commit)
  qed
qed

text \<open>Along a path from the initial configuration the committed classes are exactly the
  history component.\<close>

lemma ctrace_from_root: "ctrace \<Gamma>0 Ms \<Gamma> \<Longrightarrow> hist \<Gamma> = Ms"
  using ctrace_hist by (simp add: \<Gamma>0_def hist_def)

inductive atrace :: "'a astate \<Rightarrow> 'a set list \<Rightarrow> 'a astate \<Rightarrow> bool" where
  atrace_refl: "atrace x [] x"
| atrace_step: "\<lbrakk> atrace x Ms y; astep y M z \<rbrakk> \<Longrightarrow> atrace x (Ms @ [M]) z"

lemma atrace_snd: "atrace x Ms y \<Longrightarrow> snd y = snd x @ Ms"
  by (induction rule: atrace.induct) (auto elim: astep_elim)

lemma atrace_reach: "atrace x Ms y \<Longrightarrow> (\<lambda>x y. \<exists>M. astep x M y)\<^sup>*\<^sup>* x y"
  by (induction rule: atrace.induct) (auto intro: rtranclp.rtrancl_into_rtrancl)

lemma reach_atrace: "(\<lambda>x y. \<exists>M. astep x M y)\<^sup>*\<^sup>* x y \<Longrightarrow> \<exists>Ms. atrace x Ms y"
  by (induction rule: rtranclp_induct) (auto intro: atrace.intros)

lemma ctrace_root_iff: "(\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma>) \<longleftrightarrow> rmis Ms"
proof
  assume "\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma>"
  then obtain \<Gamma> where tr: "ctrace \<Gamma>0 Ms \<Gamma>" by blast
  have "\<Gamma> \<in> ReachG" using ctrace_reach[OF tr] unfolding ReachG_def by simp
  moreover have "hist \<Gamma> = Ms" by (rule ctrace_from_root[OF tr])
  ultimately show "rmis Ms"
    using reachable_has_rmis unfolding hist_def by (cases \<Gamma>) auto
next
  assume r: "rmis Ms"
  have "(pool Ms, Ms, {}, candidate_set (pool Ms) {}) \<in> reach_form"
    by (rule reach_form_intro[OF r]) (auto simp: is_indep_def)
  then have "\<Gamma>0 \<rightarrow>G* (pool Ms, Ms, {}, pool Ms)"
    using reachable_characterisation candidate_set_empty unfolding ReachG_def by auto
  then obtain Ms' where tr: "ctrace \<Gamma>0 Ms' (pool Ms, Ms, {}, pool Ms)"
    using reach_ctrace by blast
  then have "Ms' = Ms" using ctrace_from_root by (fastforce simp: hist_def)
  then show "\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma>" using tr by blast
qed

lemma atrace_root_iff: "(\<exists>y. atrace A0 Ms y) \<longleftrightarrow> rmis Ms"
proof
  assume "\<exists>y. atrace A0 Ms y"
  then obtain y where tr: "atrace A0 Ms y" by blast
  have "y \<in> ReachA" using atrace_reach[OF tr] unfolding ReachA_def by simp
  moreover have "snd y = Ms" using atrace_snd[OF tr] by (simp add: A0_def)
  ultimately show "rmis Ms" using reachA_iff by (cases y) auto
next
  assume "rmis Ms"
  then have "(pool Ms, Ms) \<in> ReachA" using reachA_iff by simp
  then obtain Ms' where tr: "atrace A0 Ms' (pool Ms, Ms)"
    unfolding ReachA_def using reach_atrace by blast
  then have "Ms' = Ms" using atrace_snd by (fastforce simp: A0_def)
  then show "\<exists>y. atrace A0 Ms y" using tr by blast
qed

text \<open>Theorem 3.3, consequence: T_C and T_A commit exactly the same sequences of classes,
  namely the RMIS sequences.\<close>

theorem same_commit_sequences:
  "(\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma>) \<longleftrightarrow> (\<exists>y. atrace A0 Ms y)"
  using ctrace_root_iff atrace_root_iff by simp

text \<open>The same holds for complete runs, which end in a terminal state.\<close>

theorem same_complete_commit_sequences:
  "(\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma> \<and> is_terminal \<Gamma>) \<longleftrightarrow> (\<exists>y. atrace A0 Ms y \<and> aterminal y)"
proof -
  have C: "(\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma> \<and> is_terminal \<Gamma>) \<longleftrightarrow> rmis Ms \<and> pool Ms = {}"
  proof
    assume "\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma> \<and> is_terminal \<Gamma>"
    then obtain \<Gamma> where tr: "ctrace \<Gamma>0 Ms \<Gamma>" and t: "is_terminal \<Gamma>" by blast
    have rm: "rmis Ms" using ctrace_root_iff tr by blast
    have "\<Gamma> \<in> ReachG" using ctrace_reach[OF tr] unfolding ReachG_def by simp
    then have "\<Gamma> \<in> reach_form" using reachable_characterisation by simp
    moreover have "hist \<Gamma> = Ms" by (rule ctrace_from_root[OF tr])
    ultimately have "fst \<Gamma> = pool Ms"
      unfolding reach_form_def hist_def by auto
    with t have "pool Ms = {}" unfolding is_terminal_def by (cases \<Gamma>) auto
    with rm show "rmis Ms \<and> pool Ms = {}" by simp
  next
    assume a: "rmis Ms \<and> pool Ms = {}"
    have "(pool Ms, Ms, {}, candidate_set (pool Ms) {}) \<in> reach_form"
      by (rule reach_form_intro) (use a in \<open>auto simp: is_indep_def\<close>)
    then have "\<Gamma>0 \<rightarrow>G* ({}, Ms, {}, {})"
      using reachable_characterisation candidate_set_empty a unfolding ReachG_def by auto
    then obtain Ms' where tr: "ctrace \<Gamma>0 Ms' ({}, Ms, {}, {})"
      using reach_ctrace by blast
    then have "Ms' = Ms" using ctrace_from_root by (fastforce simp: hist_def)
    moreover have "is_terminal ({}, Ms, {}, {})" by (simp add: is_terminal_def)
    ultimately show "\<exists>\<Gamma>. ctrace \<Gamma>0 Ms \<Gamma> \<and> is_terminal \<Gamma>" using tr by blast
  qed
  have A: "(\<exists>y. atrace A0 Ms y \<and> aterminal y) \<longleftrightarrow> rmis Ms \<and> pool Ms = {}"
  proof
    assume "\<exists>y. atrace A0 Ms y \<and> aterminal y"
    then obtain y where tr: "atrace A0 Ms y" and t: "aterminal y" by blast
    have "y \<in> ReachA" using atrace_reach[OF tr] unfolding ReachA_def by simp
    moreover have "snd y = Ms" using atrace_snd[OF tr] by (simp add: A0_def)
    ultimately show "rmis Ms \<and> pool Ms = {}"
      using reachA_iff t unfolding aterminal_def by (cases y) auto
  next
    assume a: "rmis Ms \<and> pool Ms = {}"
    then have "(pool Ms, Ms) \<in> ReachA" using reachA_iff by simp
    then obtain Ms' where tr: "atrace A0 Ms' (pool Ms, Ms)"
      unfolding ReachA_def using reach_atrace by blast
    then have "Ms' = Ms" using atrace_snd by (fastforce simp: A0_def)
    then show "\<exists>y. atrace A0 Ms y \<and> aterminal y"
      using tr a by (auto simp: aterminal_def)
  qed
  show ?thesis using C A by simp
qed

text \<open>Theorem 3.3, local form.  At a phase root (P, R, {}, P) with P = pool R nonempty,
  the steps of T_A leaving (P, R) are in bijection with the commit-ready configurations
  of T_C, each reached by exactly one ADD path (@{thm add_path_seq_unique}), and each
  commit-ready configuration commits to the image of the corresponding atomic step.\<close>

lemma astep_labels: "P \<noteq> {} \<Longrightarrow> {M. \<exists>y. astep (P, R) M y} = MIS_P P"
  by (auto simp: astep_iff)

theorem contraction_segments:
  assumes "rmis R" "P = pool R" "P \<noteq> {}"
  shows "bij_betw (\<lambda>M. (P, R, M, {})) {M. \<exists>y. astep (P, R) M y} (commit_ready_states P R)"
proof -
  have "P \<subseteq> V" using assms(2) pool_subset_V by simp
  from theorem_6_1_MIS_Commit_Ready_Bijection[OF this assms(3), of R]
  show ?thesis using astep_labels[OF assms(3), of R] unfolding \<Phi>_def by simp
qed

theorem contraction_commit:
  assumes "astep (P, R) M (P', R')"
  shows "(P, R, M, {}) \<rightarrow>G (P', R', {}, P')"
proof -
  from assms have ne: "P \<noteq> {}" and M: "M \<in> MIS_P P" and P': "P' = P - M" and R': "R' = R @ [M]"
    by (auto elim: astep.cases)
  have "(P, R, M, {}) \<rightarrow>G (P - M, R @ [M], {}, P - M)"
    by (rule step.Commit) (auto simp: MIS_P_nonempty[OF ne M] MIS_P_max[OF M])
  then show ?thesis using P' R' by simp
qed

end

end
