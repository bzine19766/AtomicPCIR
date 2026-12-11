theory Minor_Reductions
  imports Moon_Moser
begin

text \<open>
  Section 5 of "Configuration Quotients for Graph Coloring": Proposition 5.1 (exact
  selections give distance chi(G)), the second half of Theorem 5.2 (the elements of the
  pivot selection), and Proposition 5.4 (the pivot and size rules must not be intersected).
\<close>

context fixed_graph
begin

section \<open>Proposition 5.1: search by an exact selection\<close>

text \<open>A selection is a function from pools to sets of MISs; a sigma-step removes one of
  the selected sets from a nonempty pool.\<close>

definition sstep :: "('a set \<Rightarrow> 'a set set) \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> bool" where
  "sstep \<sigma> P P' \<longleftrightarrow> P \<noteq> {} \<and> (\<exists>M \<in> \<sigma> P. P' = P - M)"

definition sreach :: "('a set \<Rightarrow> 'a set set) \<Rightarrow> 'a set \<Rightarrow> bool" where
  "sreach \<sigma> P \<longleftrightarrow> (sstep \<sigma>)\<^sup>*\<^sup>* V P"

definition sdist :: "('a set \<Rightarrow> 'a set set) \<Rightarrow> nat" where
  "sdist \<sigma> = (LEAST n. (sstep \<sigma> ^^ n) V {})"

definition exact_selection :: "('a set \<Rightarrow> 'a set set) \<Rightarrow> bool" where
  "exact_selection \<sigma> \<longleftrightarrow>
     (\<forall>P. sreach \<sigma> P \<longrightarrow> P \<noteq> {} \<longrightarrow> \<sigma> P \<subseteq> MIS_P P \<and> exact_at P (\<sigma> P))"

lemma sreach_subset: "sreach \<sigma> P \<Longrightarrow> P \<subseteq> V"
  unfolding sreach_def
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step y z)
  then show ?case unfolding sstep_def by blast
qed

lemma sreach_step: "sreach \<sigma> P \<Longrightarrow> sstep \<sigma> P P' \<Longrightarrow> sreach \<sigma> P'"
  unfolding sreach_def by (rule rtranclp.rtrancl_into_rtrancl)

lemma sdist_lower:
  assumes ex: "exact_selection \<sigma>"
  shows "sreach \<sigma> P \<Longrightarrow> (sstep \<sigma> ^^ n) P {} \<Longrightarrow> chromatic_num P \<le> n"
proof (induction n arbitrary: P)
  case 0
  then have "P = {}" by simp
  then show ?case by (simp add: chromatic_num_empty)
next
  case (Suc n)
  obtain Q where s: "sstep \<sigma> P Q" and r: "(sstep \<sigma> ^^ n) Q {}"
    using Suc.prems(2) by (metis relpowp_Suc_E2)
  obtain M where ne: "P \<noteq> {}" and M: "M \<in> \<sigma> P" and Q: "Q = P - M"
    using s unfolding sstep_def by blast
  have PV: "P \<subseteq> V" by (rule sreach_subset[OF Suc.prems(1)])
  have MM: "M \<in> MIS_P P" using ex Suc.prems(1) ne M unfolding exact_selection_def by blast
  have "chromatic_num Q \<le> n" by (rule Suc.IH[OF sreach_step[OF Suc.prems(1) s] r])
  moreover have "chromatic_num P \<le> 1 + chromatic_num (P - M)" by (rule mis_recurrence_lower[OF PV MM])
  ultimately show ?case using Q by simp
qed

lemma sdist_upper:
  assumes ex: "exact_selection \<sigma>"
  shows "sreach \<sigma> P \<Longrightarrow> (sstep \<sigma> ^^ chromatic_num P) P {}"
proof (induction "chromatic_num P" arbitrary: P)
  case 0
  have PV: "P \<subseteq> V" by (rule sreach_subset[OF 0(2)])
  have "P = {}"
  proof (rule ccontr)
    assume "P \<noteq> {}"
    then have "0 < chromatic_num P" by (rule chromatic_pos[OF PV])
    then show False using 0(1) by simp
  qed
  then show ?case using 0(1) by simp
next
  case (Suc k)
  have PV: "P \<subseteq> V" by (rule sreach_subset[OF Suc.prems])
  have ne: "P \<noteq> {}"
  proof
    assume "P = {}"
    then show False using Suc.hyps(2) by (simp add: chromatic_num_empty)
  qed
  have "exact_at P (\<sigma> P)" using ex Suc.prems ne unfolding exact_selection_def by blast
  then obtain M where M: "M \<in> \<sigma> P" and drop: "chromatic_num (P - M) + 1 = chromatic_num P"
    unfolding exact_at_def by blast
  have s: "sstep \<sigma> P (P - M)" unfolding sstep_def using ne M by blast
  have k: "k = chromatic_num (P - M)" using drop Suc.hyps(2) by simp
  have "(sstep \<sigma> ^^ k) (P - M) {}"
    unfolding k by (rule Suc.hyps(1)[OF k sreach_step[OF Suc.prems s]])
  then have "(sstep \<sigma> ^^ Suc k) P {}" using s by (rule relpowp_Suc_I2[rotated])
  then show ?case using Suc.hyps(2) by simp
qed

theorem selection_distance:
  assumes ex: "exact_selection \<sigma>"
  shows "sdist \<sigma> = chromatic_num V"
proof -
  have rV: "sreach \<sigma> V" unfolding sreach_def by simp
  show ?thesis unfolding sdist_def
  proof (rule Least_equality)
    show "(sstep \<sigma> ^^ chromatic_num V) V {}" by (rule sdist_upper[OF ex rV])
  next
    fix n assume "(sstep \<sigma> ^^ n) V {}"
    then show "chromatic_num V \<le> n" by (rule sdist_lower[OF ex rV])
  qed
qed

section \<open>Theorem 5.2, second half: the elements of the pivot selection\<close>

lemma mis_add_vertex:
  assumes PV: "P \<subseteq> V" and v: "v \<in> P" and M': "M' \<in> MIS_P (P - cnbhd P v)"
  shows "insert v M' \<in> MIS_P P"
proof -
  have mi: "is_maximal_indep (P - cnbhd P v) M'" using M' by (simp add: MIS_P_def)
  have sub: "M' \<subseteq> P - cnbhd P v" and ind: "is_indep M'"
    and mx: "\<forall>x \<in> (P - cnbhd P v) - M'. \<exists>u \<in> M'. (u, x) \<in> E"
    using mi unfolding is_maximal_indep_def by simp_all
  have pairs: "\<forall>u\<in>M'. \<forall>w\<in>M'. u \<noteq> w \<longrightarrow> (u, w) \<notin> E" and M'V: "M' \<subseteq> V"
    using ind unfolding is_indep_def by simp_all
  have far: "(v, u) \<notin> E \<and> u \<noteq> v" if "u \<in> M'" for u
    using sub that unfolding cnbhd_def by blast
  have sub': "insert v M' \<subseteq> P" using sub v by blast
  have ind': "is_indep (insert v M')"
    unfolding is_indep_def
  proof
    show "insert v M' \<subseteq> V" using M'V v PV by blast
    show "\<forall>u\<in>insert v M'. \<forall>w\<in>insert v M'. u \<noteq> w \<longrightarrow> (u, w) \<notin> E"
    proof (intro ballI impI)
      fix u w assume u: "u \<in> insert v M'" and w: "w \<in> insert v M'" and uw: "u \<noteq> w"
      show "(u, w) \<notin> E"
      proof (cases "u = v")
        case True
        then have "w \<in> M'" using w uw by simp
        then show ?thesis using far True by blast
      next
        case False
        then have uM: "u \<in> M'" using u by simp
        show ?thesis
        proof (cases "w = v")
          case True
          have "(v, u) \<notin> E" using far[OF uM] by blast
          then show ?thesis using True sym_E unfolding sym_def by blast
        next
          case False
          then have "w \<in> M'" using w by simp
          then show ?thesis using pairs uM uw by blast
        qed
      qed
    qed
  qed
  have mx': "\<forall>x \<in> P - insert v M'. \<exists>u \<in> insert v M'. (u, x) \<in> E"
  proof
    fix x assume x: "x \<in> P - insert v M'"
    show "\<exists>u \<in> insert v M'. (u, x) \<in> E"
    proof (cases "x \<in> cnbhd P v")
      case True
      then have "(v, x) \<in> E" using x unfolding cnbhd_def by auto
      then show ?thesis by blast
    next
      case False
      then have "x \<in> (P - cnbhd P v) - M'" using x by blast
      then obtain u where "u \<in> M'" "(u, x) \<in> E" using mx by blast
      then show ?thesis by blast
    qed
  qed
  show ?thesis unfolding MIS_P_def is_maximal_indep_def using sub' ind' mx' by simp
qed

theorem pivot_elements:
  assumes PV: "P \<subseteq> V" and v: "v \<in> P"
  shows "pivot_sel P v = insert v ` MIS_P (P - cnbhd P v)"
proof (rule set_eqI)
  fix M
  show "M \<in> pivot_sel P v \<longleftrightarrow> M \<in> insert v ` MIS_P (P - cnbhd P v)"
  proof
    assume "M \<in> pivot_sel P v"
    then have M: "M \<in> MIS_P P" and vM: "v \<in> M" unfolding pivot_sel_def by simp_all
    have "M - {v} \<in> MIS_P (P - cnbhd P v)" by (rule mis_remove_vertex[OF M vM])
    moreover have "M = insert v (M - {v})" using vM by auto
    ultimately show "M \<in> insert v ` MIS_P (P - cnbhd P v)" by (rule rev_image_eqI)
  next
    assume "M \<in> insert v ` MIS_P (P - cnbhd P v)"
    then obtain M' where M': "M' \<in> MIS_P (P - cnbhd P v)" and eq: "M = insert v M'" by blast
    have "insert v M' \<in> MIS_P P" by (rule mis_add_vertex[OF PV v M'])
    then show "M \<in> pivot_sel P v" unfolding pivot_sel_def eq by simp
  qed
qed

section \<open>A graph with an edge needs two colors\<close>

lemma edge_chromatic:
  assumes u: "u \<in> V" and w: "w \<in> V" and e: "(u, w) \<in> E"
  shows "2 \<le> chromatic_num V"
proof (rule ccontr)
  assume "\<not> 2 \<le> chromatic_num V"
  then have le1: "chromatic_num V \<le> 1" by simp
  obtain Rs where val: "is_valid_coloring V Rs" and len: "length Rs = chromatic_num V"
    using chromatic_num_attained[of V] by blast
  have cov: "\<Union> (set Rs) = V" and ind: "\<forall>m \<in> set Rs. is_indep m"
    using val unfolding is_valid_coloring_def by simp_all
  have uw: "u \<noteq> w" using e irrefl_E unfolding irrefl_def by blast
  obtain A where A: "A \<in> set Rs" and uA: "u \<in> A" using u cov by blast
  obtain B where B: "B \<in> set Rs" and wB: "w \<in> B" using w cov by blast
  have "length Rs \<le> 1" using len le1 by simp
  then have "A = B" using A B by (cases Rs) auto
  then have "is_indep A" "u \<in> A" "w \<in> A" using ind A uA wB by auto
  then show False using uw e unfolding is_indep_def by blast
qed

end

section \<open>Proposition 5.4: the star K_{1,3}\<close>

definition Star_V :: "nat set" where
  "Star_V = {0, 1, 2, 3}"

definition Star_E :: "(nat \<times> nat) set" where
  "Star_E = {(0, 1), (1, 0), (0, 2), (2, 0), (0, 3), (3, 0)}"

interpretation Star: fixed_graph Star_V Star_E
proof
  show "finite Star_V" unfolding Star_V_def by simp
  show "sym Star_E" unfolding Star_E_def sym_def by auto
  show "irrefl Star_E" unfolding Star_E_def irrefl_def by auto
qed

theorem star_chromatic: "Star.chromatic_num Star_V = 2"
proof (rule antisym)
  have "Star.is_valid_coloring Star_V [{0}, {1, 2, 3}]"
    unfolding Star.is_valid_coloring_def Star.is_indep_def by (auto simp: Star_V_def Star_E_def)
  then show "Star.chromatic_num Star_V \<le> 2" using Star.chromatic_num_le by fastforce
  show "2 \<le> Star.chromatic_num Star_V"
    by (rule Star.edge_chromatic[of 0 1]) (simp_all add: Star_V_def Star_E_def)
qed

lemma star_pivot: "Star.pivot_sel Star_V 0 \<subseteq> {{0}}"
proof
  fix M assume "M \<in> Star.pivot_sel Star_V 0"
  then have M: "M \<in> Star.MIS_P Star_V" and z: "0 \<in> M" unfolding Star.pivot_sel_def by simp_all
  have MV: "M \<subseteq> Star_V" and ind: "Star.is_indep M" using M
    by (simp_all add: Star.MIS_P_def Star.is_maximal_indep_def)
  have pairs: "\<forall>u\<in>M. \<forall>w\<in>M. u \<noteq> w \<longrightarrow> (u, w) \<notin> Star_E"
    using ind unfolding Star.is_indep_def by simp
  have "x \<notin> M" if x: "x \<in> {1, 2, 3}" for x
  proof
    assume xM: "x \<in> M"
    have "(0, x) \<in> Star_E" using x unfolding Star_E_def by auto
    moreover have "0 \<noteq> x" using x by auto
    ultimately show False using pairs z xM by blast
  qed
  then have "M = {0}" using MV z unfolding Star_V_def by auto
  then show "M \<in> {{0}}" by simp
qed

theorem star_intersection: "Star.pivot_sel Star_V 0 \<inter> Star.size_sel Star_V 2 = {}"
proof (rule equals0I)
  fix M assume "M \<in> Star.pivot_sel Star_V 0 \<inter> Star.size_sel Star_V 2"
  then have "M = {0}" and "card Star_V \<le> 2 * card M"
    using star_pivot unfolding Star.size_sel_def by auto
  then show False unfolding Star_V_def by simp
qed

theorem star_rules:
  "Star.exact_at Star_V (Star.pivot_sel Star_V 0)"
  "Star.exact_at Star_V (Star.size_sel Star_V 2)"
  "Star.chromatic_num Star_V \<le> 2"
  "\<not> Star.exact_at Star_V (Star.pivot_sel Star_V 0 \<inter> Star.size_sel Star_V 2)"
proof -
  show "Star.exact_at Star_V (Star.pivot_sel Star_V 0)"
    by (rule Star.pivot_exact) (simp_all add: Star_V_def)
  show "Star.exact_at Star_V (Star.size_sel Star_V 2)"
    by (rule Star.size_exact[OF subset_refl]) (simp add: Star_V_def, simp add: star_chromatic)
  show "Star.chromatic_num Star_V \<le> 2" by (simp add: star_chromatic)
  show "\<not> Star.exact_at Star_V (Star.pivot_sel Star_V 0 \<inter> Star.size_sel Star_V 2)"
    unfolding star_intersection Star.exact_at_def by simp
qed

end
