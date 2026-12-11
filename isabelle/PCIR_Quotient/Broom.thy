theory Broom
  imports Minor_Reductions
begin

text \<open>
  Proposition 5.5 of "Configuration Quotients for Graph Coloring": keeping, for each starting
  vertex, only the greedy MIS described in the paper gives a selection of MISs that is not
  exact.  On two copies of the tree of Figure 5 (16 vertices, 14 edges) chi = 2, but the
  search by this selection needs 3 steps to empty the pool.
\<close>

section \<open>Greedy completion is maximal and independent\<close>

definition gadd :: "('b \<times> 'b) set \<Rightarrow> 'b set \<Rightarrow> 'b \<Rightarrow> 'b set" where
  "gadd F I v = (if \<forall>u\<in>I. (u, v) \<notin> F then insert v I else I)"

lemma gfold_mono: "I \<subseteq> foldl (gadd F) I xs"
proof (induction xs arbitrary: I)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "I \<subseteq> gadd F I x" unfolding gadd_def by auto
  also have "\<dots> \<subseteq> foldl (gadd F) (gadd F I x) xs" by (rule Cons.IH)
  finally show ?case by simp
qed

lemma gfold_sub: "foldl (gadd F) I xs \<subseteq> I \<union> set xs"
proof (induction xs arbitrary: I)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "foldl (gadd F) (gadd F I x) xs \<subseteq> gadd F I x \<union> set xs" by (rule Cons.IH)
  moreover have "gadd F I x \<subseteq> insert x I" unfolding gadd_def by auto
  ultimately show ?case by auto
qed

lemma gfold_max: "v \<in> set xs \<Longrightarrow> v \<in> foldl (gadd F) I xs \<or> (\<exists>u \<in> foldl (gadd F) I xs. (u, v) \<in> F)"
proof (induction xs arbitrary: I)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case
  proof (cases "v = x")
    case True
    show ?thesis
    proof (cases "\<forall>u\<in>I. (u, x) \<notin> F")
      case add: True
      have "v \<in> gadd F I x" unfolding gadd_def using add True by simp
      then show ?thesis using gfold_mono[of "gadd F I x" F xs] by auto
    next
      case False
      then obtain u where "u \<in> I" "(u, v) \<in> F" using True by blast
      moreover have "gadd F I x = I" unfolding gadd_def using False by auto
      then have "I \<subseteq> foldl (gadd F) (gadd F I x) xs" using gfold_mono[of I F xs] by simp
      ultimately show ?thesis by auto
    qed
  next
    case False
    then have "v \<in> set xs" using Cons.prems by simp
    then show ?thesis using Cons.IH by simp
  qed
qed

lemma gfold_indep:
  assumes sym: "sym F"
  shows "\<forall>u\<in>I. \<forall>w\<in>I. u \<noteq> w \<longrightarrow> (u, w) \<notin> F \<Longrightarrow>
         \<forall>u\<in>foldl (gadd F) I xs. \<forall>w\<in>foldl (gadd F) I xs. u \<noteq> w \<longrightarrow> (u, w) \<notin> F"
proof (induction xs arbitrary: I)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have "\<forall>u\<in>gadd F I x. \<forall>w\<in>gadd F I x. u \<noteq> w \<longrightarrow> (u, w) \<notin> F"
  proof (cases "\<forall>u\<in>I. (u, x) \<notin> F")
    case True
    have bk: "(x, u) \<notin> F" if "u \<in> I" for u
      using True that sym unfolding sym_def by blast
    show ?thesis unfolding gadd_def using True bk Cons.prems by auto
  next
    case False
    then show ?thesis unfolding gadd_def using Cons.prems by auto
  qed
  then show ?case using Cons.IH by simp
qed

section \<open>The graph\<close>

definition Br_base :: "(nat \<times> nat) list" where
  "Br_base = [(0, 1), (1, 2), (2, 3), (0, 4), (0, 5), (3, 6), (3, 7)]"

definition Br_edges :: "(nat \<times> nat) list" where
  "Br_edges = Br_base @ map (\<lambda>(i, j). (i + 8, j + 8)) Br_base"

definition Br_E :: "(nat \<times> nat) set" where
  "Br_E = set (Br_edges @ map (\<lambda>(i, j). (j, i)) Br_edges)"

definition Br_V :: "nat set" where
  "Br_V = set [0..<16]"

lemma Br_sym: "sym Br_E"
  unfolding Br_E_def sym_def by auto

interpretation Br: fixed_graph Br_V Br_E
proof
  show "finite Br_V" unfolding Br_V_def by simp
  show "sym Br_E" by (rule Br_sym)
  show "irrefl Br_E" unfolding irrefl_def Br_E_def Br_edges_def Br_base_def by auto
qed

section \<open>The selection: one greedy MIS per starting vertex\<close>

text \<open>Vertices are taken in order of decreasing degree in G[P], ties broken by index: the
  key (16 - degree) * 16 + v orders them so, since degrees and indices are below 16.\<close>

definition bdeg :: "nat set \<Rightarrow> nat \<Rightarrow> nat" where
  "bdeg P v = card (Set.filter (\<lambda>u. (v, u) \<in> Br_E) P)"

definition border :: "nat set \<Rightarrow> nat list \<Rightarrow> nat list" where
  "border P xs = sort_key (\<lambda>v. (16 - bdeg P v) * 16 + v) xs"

definition greedy :: "nat set \<Rightarrow> nat \<Rightarrow> nat set" where
  "greedy P s = foldl (gadd Br_E) {s}
     (border P (filter (\<lambda>v. s < v) (sorted_list_of_set P)) @
      border P (filter (\<lambda>v. v < s) (sorted_list_of_set P)))"

definition gsel :: "nat set \<Rightarrow> nat set set" where
  "gsel P = greedy P ` P"

theorem greedy_MIS:
  assumes PV: "P \<subseteq> Br_V" and s: "s \<in> P"
  shows "greedy P s \<in> Br.MIS_P P"
proof -
  have finP: "finite P" using PV unfolding Br_V_def by (rule finite_subset) simp
  define xs where "xs = border P (filter (\<lambda>v. s < v) (sorted_list_of_set P)) @
                        border P (filter (\<lambda>v. v < s) (sorted_list_of_set P))"
  have g: "greedy P s = foldl (gadd Br_E) {s} xs" unfolding greedy_def xs_def ..
  have sx: "set xs = P - {s}" unfolding xs_def border_def using finP by auto
  have sub: "greedy P s \<subseteq> P" using gfold_sub[of Br_E "{s}" xs] sx s unfolding g by auto
  have sG: "s \<in> greedy P s" using gfold_mono[of "{s}" Br_E xs] unfolding g by auto
  have pairs: "\<forall>u\<in>greedy P s. \<forall>w\<in>greedy P s. u \<noteq> w \<longrightarrow> (u, w) \<notin> Br_E"
    unfolding g by (rule gfold_indep[OF Br_sym]) simp
  have ind: "Br.is_indep (greedy P s)" unfolding Br.is_indep_def using pairs sub PV by blast
  have mx: "\<forall>v \<in> P - greedy P s. \<exists>u \<in> greedy P s. (u, v) \<in> Br_E"
  proof
    fix v assume v: "v \<in> P - greedy P s"
    then have "v \<in> set xs" using sx sG by auto
    then show "\<exists>u \<in> greedy P s. (u, v) \<in> Br_E" using gfold_max[of v xs Br_E "{s}"] v unfolding g by auto
  qed
  show ?thesis unfolding Br.MIS_P_def Br.is_maximal_indep_def using sub ind mx by simp
qed

corollary gsel_selection: "P \<subseteq> Br_V \<Longrightarrow> gsel P \<subseteq> Br.MIS_P P"
  unfolding gsel_def using greedy_MIS by auto

section \<open>The search by this selection needs three steps\<close>

definition bnext :: "nat set list \<Rightarrow> nat set list" where
  "bnext L = remdups (concat (map (\<lambda>P. if P = {} then [] else
                         map (\<lambda>s. P - greedy P s) (sorted_list_of_set P)) L))"

lemma sstep_gsel: "Br.sstep gsel P P' \<longleftrightarrow> P \<noteq> {} \<and> (\<exists>s \<in> P. P' = P - greedy P s)"
  unfolding Br.sstep_def gsel_def by auto

lemma bnext_set:
  assumes fin: "\<forall>P \<in> set L. finite P"
  shows "set (bnext L) = {P'. \<exists>P \<in> set L. Br.sstep gsel P P'}"
  unfolding bnext_def sstep_gsel using fin by (auto split: if_splits)

lemma bnext_finite: "\<forall>P \<in> set L. finite P \<Longrightarrow> \<forall>P \<in> set (bnext L). finite P"
  unfolding bnext_def by (auto split: if_splits)

definition L1 :: "nat set list" where "L1 = bnext [Br_V]"
definition L2 :: "nat set list" where "L2 = bnext L1"

lemma L1_fin: "\<forall>P \<in> set L1. finite P"
  unfolding L1_def by (rule bnext_finite) (simp add: Br_V_def)

lemma L2_fin: "\<forall>P \<in> set L2. finite P"
  unfolding L2_def by (rule bnext_finite[OF L1_fin])

lemma pow1: "Br.sstep gsel Br_V P \<longleftrightarrow> P \<in> set L1"
  unfolding L1_def using bnext_set[of "[Br_V]"] by (auto simp: Br_V_def)

lemma pow2: "(Br.sstep gsel ^^ 2) Br_V P \<longleftrightarrow> P \<in> set L2"
proof -
  have "(Br.sstep gsel ^^ 2) Br_V P \<longleftrightarrow> (\<exists>Q. Br.sstep gsel Br_V Q \<and> Br.sstep gsel Q P)"
    by (auto simp: numeral_2_eq_2)
  also have "\<dots> \<longleftrightarrow> (\<exists>Q \<in> set L1. Br.sstep gsel Q P)" by (auto simp: pow1)
  also have "\<dots> \<longleftrightarrow> P \<in> set L2" unfolding L2_def using bnext_set[OF L1_fin] by auto
  finally show ?thesis .
qed

lemma L1_ne: "{} \<notin> set L1" by eval
lemma L2_ne: "{} \<notin> set L2" by eval
lemma L3_ex: "\<exists>P \<in> set L2. P \<noteq> {} \<and> (\<exists>s \<in> P. P - greedy P s = {})" by eval

theorem broom_distance: "Br.sdist gsel = 3"
  unfolding Br.sdist_def
proof (rule Least_equality)
  obtain P where P2: "P \<in> set L2" and ne: "P \<noteq> {}" and s: "\<exists>s \<in> P. P - greedy P s = {}"
    using L3_ex by blast
  have st: "Br.sstep gsel P {}" unfolding sstep_gsel using ne s by metis
  have "(Br.sstep gsel ^^ 2) Br_V P" using pow2 P2 by simp
  then have "(Br.sstep gsel ^^ Suc 2) Br_V {}" using st by (rule relpowp_Suc_I)
  then show "(Br.sstep gsel ^^ 3) Br_V {}" by (simp add: numeral_3_eq_3)
next
  fix n assume h: "(Br.sstep gsel ^^ n) Br_V {}"
  show "3 \<le> n"
  proof (rule ccontr)
    assume "\<not> 3 \<le> n"
    then have "n = 0 \<or> n = 1 \<or> n = 2" by auto
    moreover have "Br_V \<noteq> {}" by (simp add: Br_V_def)
    ultimately show False using h pow1 pow2 L1_ne L2_ne by auto
  qed
qed

theorem broom_chromatic: "Br.chromatic_num Br_V = 2"
proof (rule antisym)
  have "Br.is_valid_coloring Br_V [{0, 2, 6, 7, 8, 10, 14, 15}, {1, 3, 4, 5, 9, 11, 12, 13}]"
    unfolding Br.is_valid_coloring_def Br.is_indep_def by eval
  then show "Br.chromatic_num Br_V \<le> 2" using Br.chromatic_num_le by fastforce
  show "2 \<le> Br.chromatic_num Br_V"
    by (rule Br.edge_chromatic[of 0 1]) (simp_all add: Br_V_def Br_E_def Br_edges_def Br_base_def)
qed

theorem broom_not_exact:
  "(\<forall>P. P \<subseteq> Br_V \<longrightarrow> gsel P \<subseteq> Br.MIS_P P) \<and> Br.sdist gsel = 3 \<and> Br.chromatic_num Br_V = 2"
  using gsel_selection broom_distance broom_chromatic by blast

corollary broom_selection_not_exact: "\<not> Br.exact_selection gsel"
proof
  assume "Br.exact_selection gsel"
  then have "Br.sdist gsel = Br.chromatic_num Br_V" by (rule Br.selection_distance)
  then show False using broom_distance broom_chromatic by simp
qed

end
