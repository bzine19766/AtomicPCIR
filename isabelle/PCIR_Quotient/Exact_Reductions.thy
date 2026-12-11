theory Exact_Reductions
  imports Quotient_PCIR
begin

text \<open>
  Section 5 of "Configuration Quotients for Graph Coloring": exact selections, the pivot
  rule (Theorem 5.2) and the size rule (Theorem 5.3).  Also the clique bound used by the
  branch and bound of Section 6: the clique number never exceeds the chromatic number.
\<close>

context fixed_graph
begin

section \<open>Exact selections\<close>

definition exact_at :: "'a set \<Rightarrow> 'a set set \<Rightarrow> bool" where
  "exact_at P \<sigma> \<longleftrightarrow> (\<exists>M \<in> \<sigma>. chromatic_num (P - M) + 1 = chromatic_num P)"

lemma chromatic_pos:
  assumes "P \<subseteq> V" "P \<noteq> {}"
  shows "0 < chromatic_num P"
proof -
  obtain Rs where "is_valid_coloring P Rs" "length Rs = chromatic_num P"
    using chromatic_num_attained[OF assms(1)] by blast
  then show ?thesis using assms(2) unfolding is_valid_coloring_def by (cases Rs) auto
qed

lemma chromatic_drop_eq:
  assumes "P \<subseteq> V" "P \<noteq> {}" "M \<in> MIS_P P" "chromatic_num (P - M) \<le> chromatic_num P - 1"
  shows "chromatic_num (P - M) + 1 = chromatic_num P"
  using mis_recurrence_lower[OF assms(1,3)] chromatic_pos[OF assms(1,2)] assms(4) by linarith

section \<open>Theorem 5.2: the pivot rule\<close>

definition pivot_sel :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a set set" where
  "pivot_sel P v = {M \<in> MIS_P P. v \<in> M}"

theorem pivot_exact:
  assumes PV: "P \<subseteq> V" and v: "v \<in> P"
  shows "exact_at P (pivot_sel P v)"
proof -
  obtain Rs where val: "is_valid_coloring P Rs" and len: "length Rs = chromatic_num P"
    using chromatic_num_attained[OF PV] by blast
  have "v \<in> \<Union> (set Rs)" using val v unfolding is_valid_coloring_def by simp
  then obtain S where S: "S \<in> set Rs" and vS: "v \<in> S" by blast
  obtain M where M: "M \<in> MIS_P P" and SM: "S \<subseteq> M" and le: "chromatic_num (P - M) \<le> length Rs - 1"
    using mis_recurrence_class[OF PV val S] by blast
  have "M \<in> pivot_sel P v" using M SM vS unfolding pivot_sel_def by blast
  moreover have "chromatic_num (P - M) + 1 = chromatic_num P"
    using chromatic_drop_eq[OF PV _ M] le len v by auto
  ultimately show ?thesis unfolding exact_at_def by blast
qed

section \<open>Theorem 5.3: the size rule\<close>

text \<open>@{term "card M \<ge> card P / r"} is written without division as
  @{term "card P \<le> r * card M"}.\<close>

definition size_sel :: "'a set \<Rightarrow> nat \<Rightarrow> 'a set set" where
  "size_sel P r = {M \<in> MIS_P P. card P \<le> r * card M}"

lemma valid_coloring_card:
  assumes PV: "P \<subseteq> V" and val: "is_valid_coloring P Rs"
  shows "card P = (\<Sum>C \<in> set Rs. card C)"
proof -
  have un: "\<Union> (set Rs) = P" and dj: "\<forall>A \<in> set Rs. \<forall>B \<in> set Rs. A \<noteq> B \<longrightarrow> A \<inter> B = {}"
    using val unfolding is_valid_coloring_def by auto
  have finP: "finite P" using PV finite_V by (rule finite_subset)
  have fin: "finite A" if "A \<in> set Rs" for A
  proof -
    have "A \<subseteq> P" using that un by blast
    then show ?thesis using finP by (rule finite_subset)
  qed
  have pw: "pairwise disjnt (set Rs)" using dj unfolding pairwise_def disjnt_def by blast
  show ?thesis using card_Union_disjoint[OF pw fin] un by simp
qed

theorem size_exact:
  assumes PV: "P \<subseteq> V" and ne: "P \<noteq> {}" and r: "chromatic_num P \<le> r"
  shows "exact_at P (size_sel P r)"
proof -
  obtain Rs where val: "is_valid_coloring P Rs" and len: "length Rs = chromatic_num P"
    using chromatic_num_attained[OF PV] by blast
  have dist: "distinct Rs" and un: "\<Union> (set Rs) = P" using val unfolding is_valid_coloring_def by auto
  have Rne: "set Rs \<noteq> {}" using un ne by auto
  define m where "m = Max (card ` set Rs)"
  have "m \<in> card ` set Rs" unfolding m_def using Rne by (intro Max_in) auto
  then obtain S where S: "S \<in> set Rs" and cS: "card S = m" by blast
  have big: "\<And>C. C \<in> set Rs \<Longrightarrow> card C \<le> card S" using cS unfolding m_def by simp
  have "card P = (\<Sum>C \<in> set Rs. card C)" by (rule valid_coloring_card[OF PV val])
  also have "\<dots> \<le> card (set Rs) * card S" using sum_bounded_above[of "set Rs" card "card S"] big by simp
  also have "card (set Rs) = chromatic_num P" using distinct_card[OF dist] len by simp
  finally have cP: "card P \<le> chromatic_num P * card S" .
  obtain M where M: "M \<in> MIS_P P" and SM: "S \<subseteq> M" and le: "chromatic_num (P - M) \<le> length Rs - 1"
    using mis_recurrence_class[OF PV val S] by blast
  have "finite P" using PV finite_V by (rule finite_subset)
  then have "finite M" using MIS_P_subset[OF M] by (rule finite_subset[rotated])
  then have "card S \<le> card M" using SM card_mono by blast
  have "chromatic_num P * card S \<le> r * card M" using r \<open>card S \<le> card M\<close> by (rule mult_le_mono)
  then have "card P \<le> r * card M" using cP by (rule le_trans[rotated])
  then have "M \<in> size_sel P r" using M unfolding size_sel_def by blast
  moreover have "chromatic_num (P - M) + 1 = chromatic_num P"
    using chromatic_drop_eq[OF PV ne M] le len by simp
  ultimately show ?thesis unfolding exact_at_def by blast
qed

section \<open>The selections allowed in Algorithm 1\<close>

text \<open>At each expansion the worker chooses the pivot rule (any pivot) or the size rule with
  the current r, but not their intersection (Proposition 5.4).\<close>

definition allowed :: "'a set \<Rightarrow> nat \<Rightarrow> 'a set set \<Rightarrow> bool" where
  "allowed P r \<sigma> \<longleftrightarrow> (\<exists>v \<in> P. \<sigma> = pivot_sel P v) \<or> \<sigma> = size_sel P r"

lemma allowed_sub: "allowed P r \<sigma> \<Longrightarrow> \<sigma> \<subseteq> MIS_P P"
  unfolding allowed_def pivot_sel_def size_sel_def by auto

lemma allowed_exact:
  assumes "P \<subseteq> V" "P \<noteq> {}" "chromatic_num P \<le> r" "allowed P r \<sigma>"
  shows "exact_at P \<sigma>"
  using assms pivot_exact size_exact unfolding allowed_def by blast

lemma allowed_size: "allowed P r (size_sel P r)"
  unfolding allowed_def by simp

section \<open>The clique bound\<close>

definition is_clique :: "'a set \<Rightarrow> bool" where
  "is_clique K \<longleftrightarrow> (\<forall>u \<in> K. \<forall>v \<in> K. u \<noteq> v \<longrightarrow> (u, v) \<in> E)"

definition clique_num :: "'a set \<Rightarrow> nat" where
  "clique_num P = Max (card ` {K. K \<subseteq> P \<and> is_clique K})"

lemma clique_le_coloring:
  assumes val: "is_valid_coloring P Rs" and KP: "K \<subseteq> P" and K: "is_clique K"
  shows "card K \<le> length Rs"
proof -
  have un: "\<Union> (set Rs) = P" and ind: "\<forall>m \<in> set Rs. is_indep m"
    using val unfolding is_valid_coloring_def by auto
  define g where "g v = (SOME C. C \<in> set Rs \<and> v \<in> C)" for v
  have g: "g v \<in> set Rs \<and> v \<in> g v" if "v \<in> K" for v
  proof -
    have "\<exists>C. C \<in> set Rs \<and> v \<in> C" using that KP un by blast
    then show ?thesis unfolding g_def by (rule someI_ex)
  qed
  have "inj_on g K"
  proof (rule inj_onI)
    fix u v assume u: "u \<in> K" and v: "v \<in> K" and eq: "g u = g v"
    show "u = v"
    proof (rule ccontr)
      assume "u \<noteq> v"
      then have "(u, v) \<in> E" using K u v unfolding is_clique_def by blast
      moreover have "u \<in> g v" "v \<in> g v" using g[OF u] g[OF v] eq by auto
      moreover have "is_indep (g v)" using ind g[OF v] by blast
      ultimately show False using \<open>u \<noteq> v\<close> unfolding is_indep_def by blast
    qed
  qed
  then have "card K = card (g ` K)" by (simp add: card_image)
  also have "\<dots> \<le> card (set Rs)" using g by (intro card_mono) auto
  also have "\<dots> \<le> length Rs" by (rule card_length)
  finally show ?thesis .
qed

theorem clique_le_chromatic:
  assumes PV: "P \<subseteq> V"
  shows "clique_num P \<le> chromatic_num P"
proof -
  obtain Rs where val: "is_valid_coloring P Rs" and len: "length Rs = chromatic_num P"
    using chromatic_num_attained[OF PV] by blast
  have finP: "finite P" using PV finite_V by (rule finite_subset)
  have sub: "{K. K \<subseteq> P \<and> is_clique K} \<subseteq> Pow P" by blast
  have fin: "finite {K. K \<subseteq> P \<and> is_clique K}"
    using finite_Pow_iff[of P] finP sub finite_subset by blast
  have ne: "{} \<in> {K. K \<subseteq> P \<and> is_clique K}" unfolding is_clique_def by blast
  show ?thesis unfolding clique_num_def
  proof (rule Max.boundedI)
    show "finite (card ` {K. K \<subseteq> P \<and> is_clique K})" using fin by (rule finite_imageI)
    show "card ` {K. K \<subseteq> P \<and> is_clique K} \<noteq> {}" using ne by blast
  next
    fix k assume "k \<in> card ` {K. K \<subseteq> P \<and> is_clique K}"
    then obtain K where "K \<subseteq> P" "is_clique K" "k = card K" by blast
    then show "k \<le> chromatic_num P" using clique_le_coloring[OF val] len by simp
  qed
qed

end

end
