theory Text_Examples
  imports Paw_Quotient
begin

text \<open>
  Claims of "Configuration Quotients for Graph Coloring" made in the running text:
  \<^item> Section 3: on the Paw there are 6 terminal atomic states but 12 ordered optimal
    colorings, and [{1}, {0,3}, {2}] is not a terminal state because {1} is not maximal;
  \<^item> Figure 1: with a pivot of maximum degree, the pivot rule explores 4 pools of the Paw;
  \<^item> Section 6: the 4x4 queen graph has chi = 5, and
    [{2,4,11,13}, {6,8,15}, {1,10,12}, {3,5,14}, {0,7,9}] is an RMIS sequence.
\<close>

section \<open>Executable characterisations\<close>

context fixed_graph
begin

lemma MIS_P_list: "MIS_P (set xs) = set (filter (is_maximal_indep (set xs)) (map set (subseqs xs)))"
  by (auto simp: MIS_P_def subseqs_powset is_maximal_indep_def)

lemma pivot_sel_list:
  "pivot_sel (set xs) v = set (filter (\<lambda>M. v \<in> M) (filter (is_maximal_indep (set xs)) (map set (subseqs xs))))"
  unfolding pivot_sel_def MIS_P_list by auto

lemma rmis_snoc_iff: "rmis (R @ [M]) \<longleftrightarrow> rmis R \<and> pool R \<noteq> {} \<and> is_maximal_indep (pool R) M"
proof
  assume "rmis (R @ [M])"
  then show "rmis R \<and> pool R \<noteq> {} \<and> is_maximal_indep (pool R) M"
    by (cases rule: rmis.cases) auto
next
  assume "rmis R \<and> pool R \<noteq> {} \<and> is_maximal_indep (pool R) M"
  then show "rmis (R @ [M])" by (auto intro: rmis_snoc)
qed

lemma rmis_iff:
  "rmis R \<longleftrightarrow> (\<forall>i \<in> set [0..<length R]. pool (take i R) \<noteq> {} \<and> is_maximal_indep (pool (take i R)) (R ! i))"
proof (induction R rule: rev_induct)
  case Nil
  then show ?case by (simp add: rmis_nil)
next
  case (snoc M R)
  have tk: "take i (R @ [M]) = take i R" "(R @ [M]) ! i = R ! i" if "i < length R" for i
    using that by (simp_all add: nth_append)
  have "(\<forall>i \<in> set [0..<length (R @ [M])]. pool (take i (R @ [M])) \<noteq> {} \<and>
            is_maximal_indep (pool (take i (R @ [M]))) ((R @ [M]) ! i)) \<longleftrightarrow>
        (\<forall>i \<in> set [0..<length R]. pool (take i R) \<noteq> {} \<and> is_maximal_indep (pool (take i R)) (R ! i)) \<and>
        pool R \<noteq> {} \<and> is_maximal_indep (pool R) M"
    by (auto simp: less_Suc_eq tk)
  then show ?case using rmis_snoc_iff snoc.IH by simp
qed

lemma rmis_head: "rmis (M # R) \<Longrightarrow> is_maximal_indep V M"
proof -
  assume "rmis (M # R)"
  then have "\<forall>i \<in> set [0..<length (M # R)]. pool (take i (M # R)) \<noteq> {} \<and>
               is_maximal_indep (pool (take i (M # R))) ((M # R) ! i)"
    by (simp only: rmis_iff)
  moreover have "0 \<in> set [0..<length (M # R)]" by simp
  ultimately have "is_maximal_indep (pool (take 0 (M # R))) ((M # R) ! 0)" by blast
  then show ?thesis by (simp add: pool_nil)
qed

lemma colorings3_list:
  "{R. is_valid_coloring (set xs) R \<and> length R = 3} =
   set (filter (is_valid_coloring (set xs))
     [[a, b, c]. a \<leftarrow> map set (subseqs xs), b \<leftarrow> map set (subseqs xs), c \<leftarrow> map set (subseqs xs)])"
proof (intro set_eqI iffI)
  fix R assume "R \<in> {R. is_valid_coloring (set xs) R \<and> length R = 3}"
  then have v: "is_valid_coloring (set xs) R" and l: "length R = 3" by auto
  obtain a b c where R: "R = [a, b, c]"
    using l by (auto simp: numeral_3_eq_3 length_Suc_conv)
  have "\<Union> (set R) = set xs" using v unfolding is_valid_coloring_def by simp
  then have "a \<in> set (map set (subseqs xs))" "b \<in> set (map set (subseqs xs))" "c \<in> set (map set (subseqs xs))"
    unfolding R by (auto simp: subseqs_powset)
  then show "R \<in> set (filter (is_valid_coloring (set xs))
     [[a, b, c]. a \<leftarrow> map set (subseqs xs), b \<leftarrow> map set (subseqs xs), c \<leftarrow> map set (subseqs xs)])"
    using v unfolding R by auto
next
  fix R assume "R \<in> set (filter (is_valid_coloring (set xs))
     [[a, b, c]. a \<leftarrow> map set (subseqs xs), b \<leftarrow> map set (subseqs xs), c \<leftarrow> map set (subseqs xs)])"
  then show "R \<in> {R. is_valid_coloring (set xs) R \<and> length R = 3}" by auto
qed

lemma sstep_iff: "sstep \<sigma> P P' \<longleftrightarrow> P \<noteq> {} \<and> (\<exists>M \<in> \<sigma> P. P' = P - M)"
  by (simp add: sstep_def)

lemma sreach_iff: "sreach \<sigma> P \<longleftrightarrow> (sstep \<sigma>)\<^sup>*\<^sup>* V P"
  by (simp add: sreach_def)

lemma reachA_iff': "(P, R) \<in> ReachA \<longleftrightarrow> rmis R \<and> P = pool R"
  by (rule reachA_iff)

end

section \<open>The Paw: 12 ordered optimal colorings, but 6 terminal states\<close>

lemmas Paw_rmis_head = fixed_graph.rmis_head[OF Paw.fixed_graph_axioms]

lemma Paw_V_list: "Paw_V = set [0, 1, 2, 3]"
  by (simp add: Paw_V_def)

theorem Paw_optimal_colorings: "card {R. Paw.is_valid_coloring Paw_V R \<and> length R = Paw.chromatic_num Paw_V} = 12"
proof -
  have Pv: "set [0, 1, 2, 3::nat] = Paw_V" by (simp add: Paw_V_def)
  have eq: "{R. Paw.is_valid_coloring Paw_V R \<and> length R = 3} =
     set (filter (Paw.is_valid_coloring Paw_V)
       [[a, b, c]. a \<leftarrow> map set (subseqs [0, 1, 2, 3]), b \<leftarrow> map set (subseqs [0, 1, 2, 3]),
                   c \<leftarrow> map set (subseqs [0, 1, 2, 3::nat])])"
    using fixed_graph.colorings3_list[OF Paw.fixed_graph_axioms, of "[0, 1, 2, 3]"] unfolding Pv .
  have "length (remdups (filter (Paw.is_valid_coloring Paw_V)
       [[a, b, c]. a \<leftarrow> map set (subseqs [0, 1, 2, 3]), b \<leftarrow> map set (subseqs [0, 1, 2, 3]),
                   c \<leftarrow> map set (subseqs [0, 1, 2, 3::nat])])) = 12"
    unfolding Paw.is_valid_coloring_def[abs_def] Paw.is_indep_def
    unfolding Paw_V_def Paw_E_def by eval
  then show ?thesis unfolding Paw_chromatic eq card_set .
qed

theorem Paw_terminal_states: "card {R. ({}, R) \<in> fixed_graph.ReachA Paw_V Paw_E} = 6"
proof -
  have eq: "{R. ({}, R) \<in> fixed_graph.ReachA Paw_V Paw_E} =
            set (map snd (filter (\<lambda>s. fst s = {}) Paw_astates))"
    unfolding Paw_ReachA_eq by force
  have "length (remdups (map snd (filter (\<lambda>s. fst s = {}) Paw_astates))) = 6" by eval
  then show ?thesis unfolding eq card_set .
qed

definition Paw_missing :: "nat set list" where
  "Paw_missing = [{1}, {0, 3}, {2}]"

theorem Paw_missing_coloring:
  "Paw.is_valid_coloring Paw_V Paw_missing \<and> length Paw_missing = Paw.chromatic_num Paw_V \<and>
   ({}, Paw_missing) \<notin> fixed_graph.ReachA Paw_V Paw_E"
proof (intro conjI)
  show "Paw.is_valid_coloring Paw_V Paw_missing"
    unfolding Paw.is_valid_coloring_def Paw.is_indep_def
    unfolding Paw_V_def Paw_E_def Paw_missing_def by eval
  show "length Paw_missing = Paw.chromatic_num Paw_V"
    by (simp add: Paw_chromatic Paw_missing_def)
  have nm: "\<not> Paw.is_maximal_indep Paw_V {1}"
    unfolding Paw.is_maximal_indep_def Paw.is_indep_def
    unfolding Paw_V_def Paw_E_def by eval
  show "({}, Paw_missing) \<notin> fixed_graph.ReachA Paw_V Paw_E"
    unfolding fixed_graph.reachA_iff'[OF Paw.fixed_graph_axioms] Paw_missing_def
    using Paw_rmis_head nm by blast
qed

section \<open>The Paw: the pivot rule explores 4 pools\<close>

text \<open>The pivot is a vertex of maximum degree in G[P], the smallest one on ties.\<close>

definition paw_deg :: "nat set \<Rightarrow> nat \<Rightarrow> nat" where
  "paw_deg P v = card (Set.filter (\<lambda>u. (v, u) \<in> Paw_E) P)"

definition paw_pivot :: "nat set \<Rightarrow> nat" where
  "paw_pivot P = hd (sort_key (\<lambda>v. (4 - paw_deg P v) * 4 + v) (sorted_list_of_set P))"

definition paw_sel :: "nat set \<Rightarrow> nat set set" where
  "paw_sel P = fixed_graph.pivot_sel Paw_V Paw_E P (paw_pivot P)"

lemmas Paw_pivot_sel_list = fixed_graph.pivot_sel_list[OF Paw.fixed_graph_axioms]

lemma paw_sel_V: "paw_sel {0, 1, 2, 3} = {{2}}"
proof -
  have "paw_sel (set [0, 1, 2, 3]) = {{2}}"
    unfolding paw_sel_def Paw_pivot_sel_list Paw.is_maximal_indep_def[abs_def] Paw.is_indep_def
    unfolding Paw_V_def Paw_E_def paw_pivot_def paw_deg_def by eval
  then show ?thesis by simp
qed

lemma paw_sel_013: "paw_sel {0, 1, 3} = {{0, 3}}"
proof -
  have "paw_sel (set [0, 1, 3]) = {{0, 3}}"
    unfolding paw_sel_def Paw_pivot_sel_list Paw.is_maximal_indep_def[abs_def] Paw.is_indep_def
    unfolding Paw_V_def Paw_E_def paw_pivot_def paw_deg_def by eval
  then show ?thesis by simp
qed

lemma paw_sel_1: "paw_sel {1} = {{1}}"
proof -
  have "paw_sel (set [1]) = {{1}}"
    unfolding paw_sel_def Paw_pivot_sel_list Paw.is_maximal_indep_def[abs_def] Paw.is_indep_def
    unfolding Paw_V_def Paw_E_def paw_pivot_def paw_deg_def by eval
  then show ?thesis by simp
qed

lemmas Paw_sstep_iff = fixed_graph.sstep_iff[OF Paw.fixed_graph_axioms]

lemma paw_step_V: "fixed_graph.sstep paw_sel {0, 1, 2, 3} P' \<longleftrightarrow> P' = {0, 1, 3}"
proof -
  have a: "{0, 1, 2, 3} - {2} = {0, 1, 3::nat}" by auto
  show ?thesis by (simp add: Paw_sstep_iff paw_sel_V[simplified] a[simplified])
qed

lemma paw_step_013: "fixed_graph.sstep paw_sel {0, 1, 3} P' \<longleftrightarrow> P' = {1}"
proof -
  have b: "{0, 1, 3} - {0, 3} = {1::nat}" by auto
  show ?thesis by (simp add: Paw_sstep_iff paw_sel_013[simplified] b[simplified])
qed

lemma paw_step_1: "fixed_graph.sstep paw_sel {1} P' \<longleftrightarrow> P' = {}"
  by (simp add: Paw_sstep_iff paw_sel_1[simplified])

lemma paw_step_0: "\<not> fixed_graph.sstep paw_sel {} P'"
  by (simp add: Paw_sstep_iff)

theorem Paw_pivot_pools:
  "{P. fixed_graph.sreach Paw_V paw_sel P} = {{0, 1, 2, 3}, {0, 1, 3}, {1}, {}}"
proof (intro set_eqI iffI)
  fix P assume "P \<in> {P. fixed_graph.sreach Paw_V paw_sel P}"
  then have "(fixed_graph.sstep paw_sel)\<^sup>*\<^sup>* Paw_V P"
    by (simp add: fixed_graph.sreach_iff[OF Paw.fixed_graph_axioms])
  then show "P \<in> {{0, 1, 2, 3}, {0, 1, 3}, {1}, {}}"
  proof (induction rule: rtranclp_induct)
    case base
    then show ?case by (simp add: Paw_V_def)
  next
    case (step Q Q')
    from step.IH have "Q = {0, 1, 2, 3} \<or> Q = {0, 1, 3} \<or> Q = {1} \<or> Q = {}" by simp
    then show ?case using step.hyps(2)
      by (elim disjE) (simp_all add: paw_step_V[simplified] paw_step_013[simplified] paw_step_1[simplified] paw_step_0)
  qed
next
  fix P assume P: "P \<in> {{0, 1, 2, 3}, {0, 1, 3}, {1}, {} :: nat set}"
  let ?s = "fixed_graph.sstep paw_sel"
  have r0: "?s\<^sup>*\<^sup>* Paw_V {0, 1, 2, 3}" by (simp add: Paw_V_def)
  have r1: "?s\<^sup>*\<^sup>* Paw_V {0, 1, 3}" using r0 paw_step_V[of "{0, 1, 3}"]
    by (simp add: rtranclp.rtrancl_into_rtrancl)
  have r2: "?s\<^sup>*\<^sup>* Paw_V {1}" using r1 paw_step_013[of "{1}"]
    by (simp add: rtranclp.rtrancl_into_rtrancl)
  have r3: "?s\<^sup>*\<^sup>* Paw_V {}" using r2 paw_step_1[of "{}"]
    by (simp add: rtranclp.rtrancl_into_rtrancl)
  have "?s\<^sup>*\<^sup>* Paw_V P"
  proof -
    from P have "P = {0, 1, 2, 3} \<or> P = {0, 1, 3} \<or> P = {1} \<or> P = {}" by simp
    then show ?thesis using r0 r1 r2 r3 by (elim disjE) simp_all
  qed
  then show "P \<in> {P. fixed_graph.sreach Paw_V paw_sel P}"
    by (simp add: fixed_graph.sreach_iff[OF Paw.fixed_graph_axioms])
qed

corollary Paw_pivot_count: "card {P. fixed_graph.sreach Paw_V paw_sel P} = 4"
proof -
  have "card {{0, 1, 2, 3}, {0, 1, 3}, {1}, {} :: nat set} = 4" by eval
  then show ?thesis unfolding Paw_pivot_pools .
qed

section \<open>The 4x4 queen graph\<close>

text \<open>Squares are numbered 0..15 row by row; two squares are adjacent when they share a row,
  a column or a diagonal.\<close>

definition qd :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "qd a b = (if a \<le> b then b - a else a - b)"

lemma qd_sym: "qd a b = qd b a"
  by (simp add: qd_def)

definition Q_V :: "nat set" where
  "Q_V = set [0..<16]"

definition qadj :: "nat \<Rightarrow> nat \<Rightarrow> bool" where
  "qadj u v \<longleftrightarrow> u \<noteq> v \<and> (u div 4 = v div 4 \<or> u mod 4 = v mod 4 \<or>
                    qd (u div 4) (v div 4) = qd (u mod 4) (v mod 4))"

definition Q_E :: "(nat \<times> nat) set" where
  "Q_E = {(u, v). qadj u v}"

lemma Q_E_mem: "((u, v) \<in> Q_E) = qadj u v"
  by (simp add: Q_E_def)

interpretation Q: fixed_graph Q_V Q_E
proof
  show "finite Q_V" by (simp add: Q_V_def)
  show "sym Q_E" unfolding sym_def Q_E_def qadj_def using qd_sym by auto
  show "irrefl Q_E" unfolding irrefl_def Q_E_def qadj_def by auto
qed

definition QA :: "nat set" where "QA = {2, 4, 11, 13}"
definition QB :: "nat set" where "QB = {1, 7, 8, 14}"

lemma Q_big_list:
  "\<forall>xs \<in> set (subseqs [0..<16]). 4 \<le> card (set xs) \<and> Q.is_indep (set xs) \<longrightarrow> set xs = QA \<or> set xs = QB"
  unfolding Q.is_indep_def
    unfolding Q_V_def Q_E_mem qadj_def qd_def QA_def QB_def by eval

lemma Q_indep_big:
  assumes ind: "Q.is_indep S" and c: "4 \<le> card S"
  shows "S = QA \<or> S = QB"
proof -
  have "S \<subseteq> Q_V" using ind unfolding Q.is_indep_def by simp
  then have "S \<subseteq> set [0..<16]" unfolding Q_V_def .
  then have "S \<in> set ` set (subseqs [0..<16])" by (simp add: subseqs_powset)
  then obtain xs where xs: "xs \<in> set (subseqs [0..<16])" and S: "S = set xs" by blast
  show ?thesis using Q_big_list xs ind c unfolding S by blast
qed

lemma QA_QB: "card QA = 4" "card QB = 4" "QA \<noteq> QB"
proof -
  show "card QA = 4" "card QB = 4" by (simp_all add: QA_def QB_def)
  have "2 \<in> QA" "2 \<notin> QB" by (simp_all add: QA_def QB_def)
  then show "QA \<noteq> QB" by blast
qed

lemma Q_indep_le3: "Q.is_indep S \<Longrightarrow> S \<notin> {QA, QB} \<Longrightarrow> card S \<le> 3"
  using Q_indep_big by fastforce

theorem queen_lower: "5 \<le> Q.chromatic_num Q_V"
proof (rule ccontr)
  assume small: "\<not> 5 \<le> Q.chromatic_num Q_V"
  obtain R where val: "Q.is_valid_coloring Q_V R" and len: "length R = Q.chromatic_num Q_V"
    using Q.chromatic_num_attained[of Q_V] by auto
  have dist: "distinct R" and ind: "\<forall>m \<in> set R. Q.is_indep m" and cov: "\<Union> (set R) = Q_V"
    using val unfolding Q.is_valid_coloring_def by auto
  have c: "card (set R) \<le> 4" using small len distinct_card[OF dist] by simp
  have fin: "\<forall>m \<in> set R. finite m"
    using ind Q.finite_V unfolding Q.is_indep_def by (auto intro: finite_subset)
  have "card Q_V = 16" by (simp add: Q_V_def)
  then have big: "16 \<le> (\<Sum>m \<in> set R. card m)"
    using card_Union_le_sum_card[of "set R"] cov by simp
  define X where "X = set R \<inter> {QA, QB}"
  define Y where "Y = set R - {QA, QB}"
  have split: "(\<Sum>m \<in> set R. card m) = (\<Sum>m \<in> X. card m) + (\<Sum>m \<in> Y. card m)"
    unfolding X_def Y_def by (rule sum.Int_Diff) simp
  have bX: "card m \<le> 4" if "m \<in> X" for m using that by (auto simp: X_def QA_QB)
  have sX: "(\<Sum>m \<in> X. card m) \<le> card X * 4"
    using sum_bounded_above[of X card 4, OF bX] by simp
  have bY: "card m \<le> 3" if "m \<in> Y" for m using that ind Q_indep_le3 by (auto simp: Y_def)
  have sY: "(\<Sum>m \<in> Y. card m) \<le> card Y * 3"
    using sum_bounded_above[of Y card 3, OF bY] by simp
  have cX: "card X \<le> 2"
  proof -
    have "card X \<le> card {QA, QB}" unfolding X_def by (rule card_mono) auto
    also have "\<dots> = 2" using QA_QB by simp
    finally show ?thesis .
  qed
  have cXR: "card X \<le> card (set R)" unfolding X_def by (rule card_mono) auto
  have cY: "card Y = card (set R) - card X"
    unfolding X_def Y_def by (rule card_Diff_subset_Int) simp
  show False using big split sX sY cX cXR cY c by linarith
qed

definition QR :: "nat set list" where
  "QR = [{2, 4, 11, 13}, {6, 8, 15}, {1, 10, 12}, {3, 5, 14}, {0, 7, 9}]"

lemma QR_valid: "Q.is_valid_coloring Q_V QR"
  unfolding Q.is_valid_coloring_def Q.is_indep_def
    unfolding Q_V_def Q_E_mem qadj_def qd_def QR_def by eval

theorem queen_chromatic: "Q.chromatic_num Q_V = 5"
proof (rule antisym)
  have "Q.chromatic_num Q_V \<le> length QR" by (rule Q.chromatic_num_le[OF QR_valid])
  then show "Q.chromatic_num Q_V \<le> 5" by (simp add: QR_def)
  show "5 \<le> Q.chromatic_num Q_V" by (rule queen_lower)
qed

theorem queen_rmis: "Q.rmis QR"
  unfolding Q.rmis_iff Q.pool_def Q.is_maximal_indep_def Q.is_indep_def
  unfolding Q_V_def Q_E_mem qadj_def qd_def QR_def by eval

theorem queen_terminal: "({}, QR) \<in> Q.ReachA \<and> length QR = Q.chromatic_num Q_V"
proof
  have "Q.pool QR = {}" unfolding Q.pool_def unfolding Q_V_def QR_def by eval
  then show "({}, QR) \<in> Q.ReachA" using queen_rmis Q.reachA_iff by simp
  show "length QR = Q.chromatic_num Q_V" by (simp add: queen_chromatic QR_def)
qed

end
