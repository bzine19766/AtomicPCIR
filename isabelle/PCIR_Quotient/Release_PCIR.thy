theory Release_PCIR
  imports Exact_Reductions
begin

text \<open>
  Section 4.3 of "Configuration Quotients for Graph Coloring": Release PCIR and the
  theorem on the correctness of release.

  The system is stated for an arbitrary catalogue K of independent sets, as in the remark
  after the theorem; the paper's system is K = MIS(G).  A pool P is reachable from V with
  at most k commits iff V - P is covered by k members of K (Theorem release_cover); this
  equals k-colorability of G[V - P] when every independent set extends to a member of K
  (Theorem release_correct), in particular for K = MIS(G) (Theorem release_MIS).
\<close>

datatype 'a rlabel = Rel 'a | Com "'a set"

context fixed_graph
begin

section \<open>The system T_R\<close>

text \<open>A release returns a colored vertex to the pool at cost 0; a commit removes a member
  of the catalogue contained in a nonempty pool, at cost 1.  The goal, the empty pool, is not
  terminal: releases stay enabled there.\<close>

inductive rstep :: "'a set set \<Rightarrow> 'a set \<Rightarrow> 'a rlabel \<Rightarrow> 'a set \<Rightarrow> bool" for K where
  release: "\<lbrakk> v \<in> V; v \<notin> P \<rbrakk> \<Longrightarrow> rstep K P (Rel v) (insert v P)"
| commit: "\<lbrakk> I \<in> K; I \<subseteq> P; P \<noteq> {} \<rbrakk> \<Longrightarrow> rstep K P (Com I) (P - I)"

text \<open>@{term "rreach K P k"}: the pool P is reached from V by a path with exactly k commits.\<close>

inductive rreach :: "'a set set \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool" for K where
  start: "rreach K V 0"
| rel: "\<lbrakk> rreach K P k; rstep K P (Rel v) P' \<rbrakk> \<Longrightarrow> rreach K P' k"
| com: "\<lbrakk> rreach K P k; rstep K P (Com I) P' \<rbrakk> \<Longrightarrow> rreach K P' (Suc k)"

lemma rstep_Com: "rstep K P (Com I) P' \<longleftrightarrow> I \<in> K \<and> I \<subseteq> P \<and> P \<noteq> {} \<and> P' = P - I"
  by (auto elim: rstep.cases intro: rstep.commit)

lemma rstep_Rel: "rstep K P (Rel v) P' \<longleftrightarrow> v \<in> V \<and> v \<notin> P \<and> P' = insert v P"
  by (auto elim: rstep.cases intro: rstep.release)

lemma rreach_release: "rreach K P k \<Longrightarrow> v \<in> V \<Longrightarrow> v \<notin> P \<Longrightarrow> rreach K (insert v P) k"
  by (rule rreach.rel) (auto intro: rstep.release)

lemma rreach_commit: "rreach K P k \<Longrightarrow> I \<in> K \<Longrightarrow> I \<subseteq> P \<Longrightarrow> P \<noteq> {} \<Longrightarrow> rreach K (P - I) (Suc k)"
  by (rule rreach.com) (auto intro: rstep.commit)

lemma rreach_subset: "rreach K P k \<Longrightarrow> P \<subseteq> V"
  by (induction rule: rreach.induct) (auto elim: rstep.cases)

definition covers :: "'a set set \<Rightarrow> 'a set \<Rightarrow> nat \<Rightarrow> bool" where
  "covers K S k \<longleftrightarrow> (\<exists>Is. set Is \<subseteq> K \<and> length Is \<le> k \<and> S \<subseteq> \<Union> (set Is))"

section \<open>An execution gives a cover\<close>

lemma rreach_cover:
  assumes "rreach K P k"
  shows "\<exists>Is. set Is \<subseteq> K \<and> length Is = k \<and> V - P \<subseteq> \<Union> (set Is)"
  using assms
proof (induction rule: rreach.induct)
  case start
  then show ?case by (intro exI[of _ "[]"]) simp
next
  case (rel P k v P')
  then obtain Is where "set Is \<subseteq> K" "length Is = k" "V - P \<subseteq> \<Union> (set Is)" by blast
  moreover have "P' = insert v P" using rel.hyps(2) by (simp add: rstep_Rel)
  ultimately show ?case by blast
next
  case (com P k I P')
  then obtain Is where Is: "set Is \<subseteq> K" "length Is = k" "V - P \<subseteq> \<Union> (set Is)" by blast
  from com.hyps(2) have I: "I \<in> K" and P': "P' = P - I" by (simp_all add: rstep_Com)
  have "set (I # Is) \<subseteq> K" "length (I # Is) = Suc k" "V - P' \<subseteq> \<Union> (set (I # Is))"
    using Is I P' by auto
  then show ?case by blast
qed

section \<open>A cover gives an execution\<close>

text \<open>Releasing a whole finite set of vertices costs no commit.\<close>

lemma rreach_release_set:
  assumes "finite A" "A \<subseteq> V" "rreach K P k"
  shows "rreach K (P \<union> A) k"
  using assms
proof (induction A rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert a A)
  then have r: "rreach K (P \<union> A) k" by simp
  show ?case
  proof (cases "a \<in> P \<union> A")
    case True
    then have "P \<union> insert a A = P \<union> A" by blast
    then show ?thesis using r by simp
  next
    case False
    have "rreach K (insert a (P \<union> A)) k"
      by (rule rreach_release[OF r]) (use insert.prems False in auto)
    then show ?thesis by simp
  qed
qed

lemma rreach_after_list:
  assumes cat: "K \<subseteq> Pow V" and Is: "set Is \<subseteq> K" and r: "rreach K P j"
  shows "\<exists>j' \<le> j + length Is. rreach K (P - \<Union> (set Is)) j'"
  using Is r
proof (induction Is arbitrary: P j)
  case Nil
  then show ?case by auto
next
  case (Cons I Is)
  have IK: "I \<in> K" and IsK: "set Is \<subseteq> K" using Cons.prems(1) by auto
  have IV: "I \<subseteq> V" using cat IK by blast
  have finI: "finite I" using IV finite_V finite_subset by blast
  show ?case
  proof (cases "I = {}")
    case True
    obtain j' where j': "j' \<le> j + length Is" and r': "rreach K (P - \<Union> (set Is)) j'"
      using Cons.IH[OF IsK Cons.prems(2)] by blast
    have "P - \<Union> (set (I # Is)) = P - \<Union> (set Is)" using True by simp
    then show ?thesis using j' r' by (intro exI[of _ j']) simp
  next
    case False
    \<comment> \<open>Release the colored vertices of I, then commit I.\<close>
    have r1: "rreach K (P \<union> I) j" by (rule rreach_release_set[OF finI IV Cons.prems(2)])
    have "rreach K ((P \<union> I) - I) (Suc j)"
      by (rule rreach_commit[OF r1 IK]) (use False in auto)
    moreover have "(P \<union> I) - I = P - I" by blast
    ultimately have r2: "rreach K (P - I) (Suc j)" by simp
    obtain j' where "j' \<le> Suc j + length Is" "rreach K (P - I - \<Union> (set Is)) j'"
      using Cons.IH[OF IsK r2] by blast
    moreover have "P - I - \<Union> (set Is) = P - \<Union> (set (I # Is))" by auto
    ultimately show ?thesis by auto
  qed
qed

theorem release_cover:
  assumes cat: "K \<subseteq> Pow V" and PV: "P \<subseteq> V"
  shows "(\<exists>j \<le> k. rreach K P j) \<longleftrightarrow> covers K (V - P) k"
proof
  assume "\<exists>j \<le> k. rreach K P j"
  then obtain j where "j \<le> k" "rreach K P j" by blast
  then show "covers K (V - P) k" using rreach_cover unfolding covers_def by fastforce
next
  assume "covers K (V - P) k"
  then obtain Is where Is: "set Is \<subseteq> K" and len: "length Is \<le> k" and cov: "V - P \<subseteq> \<Union> (set Is)"
    unfolding covers_def by blast
  obtain j where j: "j \<le> 0 + length Is" and r: "rreach K (V - \<Union> (set Is)) j"
    using rreach_after_list[OF cat Is rreach.start] by blast
  \<comment> \<open>Finally release the vertices of P that were colored.\<close>
  define A where "A = P - (V - \<Union> (set Is))"
  have "finite A" "A \<subseteq> V" unfolding A_def using PV finite_V finite_subset by auto
  then have "rreach K ((V - \<Union> (set Is)) \<union> A) j" using r by (rule rreach_release_set)
  moreover have "(V - \<Union> (set Is)) \<union> A = P" unfolding A_def using PV cov by blast
  ultimately have "rreach K P j" by simp
  then show "\<exists>j \<le> k. rreach K P j" using j len by (intro exI[of _ j]) simp
qed

section \<open>Covers and colorings\<close>

lemma indep_subset: "is_indep I \<Longrightarrow> J \<subseteq> I \<Longrightarrow> is_indep J"
  unfolding is_indep_def by blast

lemma chromatic_remove_indep:
  assumes SV: "S \<subseteq> V" and I: "is_indep I"
  shows "chromatic_num S \<le> 1 + chromatic_num (S - I)"
proof (cases "S \<inter> I = {}")
  case True
  then have "S - I = S" by blast
  then show ?thesis by simp
next
  case False
  have "S - I \<subseteq> V" using SV by blast
  then obtain Rs where val: "is_valid_coloring (S - I) Rs" and len: "length Rs = chromatic_num (S - I)"
    using chromatic_num_attained by blast
  have "S - (S \<inter> I) = S - I" by blast
  then have val': "is_valid_coloring (S - (S \<inter> I)) Rs" using val by simp
  have "is_indep (S \<inter> I)" using indep_subset[OF I] by blast
  then have "is_valid_coloring S (Rs @ [S \<inter> I])"
    by (rule valid_coloring_snoc[OF val' _ False]) blast
  from chromatic_num_le[OF this] show ?thesis using len by simp
qed

lemma cover_chromatic:
  assumes SV: "S \<subseteq> V" and ind: "\<forall>I \<in> set Is. is_indep I" and cov: "S \<subseteq> \<Union> (set Is)"
  shows "chromatic_num S \<le> length Is"
  using ind cov SV
proof (induction Is arbitrary: S)
  case Nil
  then have "S = {}" by simp
  then show ?case by (simp add: chromatic_num_empty)
next
  case (Cons I Is)
  have "chromatic_num S \<le> 1 + chromatic_num (S - I)"
    using chromatic_remove_indep[OF Cons.prems(3)] Cons.prems(1) by simp
  moreover have "chromatic_num (S - I) \<le> length Is"
    using Cons.IH[of "S - I"] Cons.prems by auto
  ultimately show ?case by simp
qed

lemma chromatic_cover:
  assumes SV: "S \<subseteq> V" and ext: "\<And>J. is_indep J \<Longrightarrow> \<exists>I \<in> K. J \<subseteq> I"
  shows "covers K S (chromatic_num S)"
proof -
  obtain Rs where val: "is_valid_coloring S Rs" and len: "length Rs = chromatic_num S"
    using chromatic_num_attained[OF SV] by blast
  have cls: "\<forall>C \<in> set Rs. is_indep C" and un: "\<Union> (set Rs) = S"
    using val unfolding is_valid_coloring_def by auto
  define g where "g C = (SOME I. I \<in> K \<and> C \<subseteq> I)" for C
  have g: "g C \<in> K \<and> C \<subseteq> g C" if "C \<in> set Rs" for C
    unfolding g_def using ext cls that by (metis (mono_tags, lifting) someI_ex)
  have "set (map g Rs) \<subseteq> K" using g by auto
  moreover have "length (map g Rs) \<le> chromatic_num S" using len by simp
  moreover have "S \<subseteq> \<Union> (set (map g Rs))" using g un by fastforce
  ultimately show ?thesis unfolding covers_def by blast
qed

section \<open>Theorem (correctness of release)\<close>

theorem release_correct:
  assumes cat: "\<forall>I \<in> K. is_indep I" and ext: "\<And>J. is_indep J \<Longrightarrow> \<exists>I \<in> K. J \<subseteq> I"
    and PV: "P \<subseteq> V"
  shows "(\<exists>j \<le> k. rreach K P j) \<longleftrightarrow> chromatic_num (V - P) \<le> k"
proof -
  have catV: "K \<subseteq> Pow V" using cat unfolding is_indep_def by blast
  have "(\<exists>j \<le> k. rreach K P j) \<longleftrightarrow> covers K (V - P) k" by (rule release_cover[OF catV PV])
  also have "\<dots> \<longleftrightarrow> chromatic_num (V - P) \<le> k"
  proof
    assume "covers K (V - P) k"
    then obtain Is where "set Is \<subseteq> K" "length Is \<le> k" "V - P \<subseteq> \<Union> (set Is)"
      unfolding covers_def by blast
    moreover have "\<forall>I \<in> set Is. is_indep I" using cat \<open>set Is \<subseteq> K\<close> by blast
    ultimately show "chromatic_num (V - P) \<le> k" using cover_chromatic[of "V - P" Is] by auto
  next
    assume le: "chromatic_num (V - P) \<le> k"
    have "covers K (V - P) (chromatic_num (V - P))" by (rule chromatic_cover) (use ext in auto)
    then show "covers K (V - P) k" using le unfolding covers_def by auto
  qed
  finally show ?thesis .
qed

text \<open>The least number of commits reaching P is the chromatic number of the colored set.\<close>

corollary release_least:
  assumes cat: "\<forall>I \<in> K. is_indep I" and ext: "\<And>J. is_indep J \<Longrightarrow> \<exists>I \<in> K. J \<subseteq> I"
    and PV: "P \<subseteq> V"
  shows "(LEAST k. rreach K P k) = chromatic_num (V - P)"
proof (rule Least_equality)
  obtain j where "j \<le> chromatic_num (V - P)" "rreach K P j"
    using release_correct[OF cat ext PV, of "chromatic_num (V - P)"] by blast
  moreover have "chromatic_num (V - P) \<le> j"
    using release_correct[OF cat ext PV, of j] \<open>rreach K P j\<close> by blast
  ultimately show "rreach K P (chromatic_num (V - P))" by (metis le_antisym)
next
  fix k assume "rreach K P k"
  then show "chromatic_num (V - P) \<le> k" using release_correct[OF cat ext PV, of k] by blast
qed

text \<open>The paper's system: the catalogue is MIS(G), listed once.\<close>

lemma MIS_V_catalogue: "\<forall>I \<in> MIS_P V. is_indep I"
  unfolding MIS_P_def is_maximal_indep_def by blast

lemma MIS_V_extends: "is_indep J \<Longrightarrow> \<exists>I \<in> MIS_P V. J \<subseteq> I"
  using independent_set_extension[of V J] unfolding is_indep_def by blast

theorem release_MIS:
  assumes "P \<subseteq> V"
  shows "(\<exists>j \<le> k. rreach (MIS_P V) P j) \<longleftrightarrow> chromatic_num (V - P) \<le> k"
  by (rule release_correct[OF MIS_V_catalogue MIS_V_extends assms])

corollary release_least_cost:
  "(LEAST k. rreach (MIS_P V) {} k) = chromatic_num V"
  using release_least[OF MIS_V_catalogue MIS_V_extends, of "{}"] by simp

end

end
