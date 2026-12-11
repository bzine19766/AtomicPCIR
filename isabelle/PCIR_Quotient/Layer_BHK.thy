theory Layer_BHK
  imports Release_PCIR
begin

text \<open>
  Section 4.4 of "Configuration Quotients for Graph Coloring": evaluating a layer without its
  steps, after Bjoerklund, Husfeldt and Koivisto, "Set partitioning via inclusion-exclusion",
  SIAM J. Comput. 39(2), 2009 (Lemma 1, Lemma 3 and Proposition 1 there).

  For a finite set N and a family F of subsets of N, the number of k-tuples over F whose
  union is N equals the alternating sum over X of the k-th power of the number of members
  of F inside X.  For F the independent sets of G this is the theorem of the paper: the
  number a_k of k-tuples of independent sets covering V is the alternating sum of
  i(X)^k, and G is k-colorable iff a_k > 0.
\<close>

section \<open>Sums over the subsets of a finite set\<close>

lemma sum_Pow_power_card:
  fixes c :: "'r::comm_semiring_1"
  assumes "finite A"
  shows "(\<Sum>X\<in>Pow A. c ^ card X) = (1 + c) ^ card A"
  using assms
proof (induction rule: finite_induct)
  case empty
  then show ?case by simp
next
  case (insert a A)
  have finP: "finite (Pow A)" using insert.hyps(1) by simp
  have disj: "Pow A \<inter> insert a ` Pow A = {}" using insert.hyps(2) by blast
  have inj: "inj_on (insert a) (Pow A)"
    using insert.hyps(2) unfolding inj_on_def by (metis Pow_iff insert_absorb insert_ident subset_iff)
  have cardI: "card (insert a X) = Suc (card X)" if "X \<in> Pow A" for X
  proof -
    have "finite X" using that insert.hyps(1) finite_subset by blast
    moreover have "a \<notin> X" using that insert.hyps(2) by blast
    ultimately show ?thesis by simp
  qed
  have "(\<Sum>X\<in>Pow (insert a A). c ^ card X)
        = (\<Sum>X\<in>Pow A. c ^ card X) + (\<Sum>X\<in>insert a ` Pow A. c ^ card X)"
    unfolding Pow_insert using finP disj by (simp add: sum.union_disjoint)
  also have "(\<Sum>X\<in>insert a ` Pow A. c ^ card X) = (\<Sum>X\<in>Pow A. c ^ card (insert a X))"
    using sum.reindex[OF inj, of "\<lambda>X. c ^ card X"] by simp
  also have "\<dots> = (\<Sum>X\<in>Pow A. c * c ^ card X)"
    using cardI by (intro sum.cong) simp_all
  also have "\<dots> = c * (\<Sum>X\<in>Pow A. c ^ card X)" by (simp add: sum_distrib_left)
  finally have "(\<Sum>X\<in>Pow (insert a A). c ^ card X) = (1 + c) * (\<Sum>X\<in>Pow A. c ^ card X)"
    by (simp add: algebra_simps)
  then show ?case using insert.IH insert.hyps by simp
qed

lemma alt_sum_Pow:
  assumes "finite A"
  shows "(\<Sum>X\<in>Pow A. (-1::int) ^ card X) = (if A = {} then 1 else 0)"
proof -
  have "(\<Sum>X\<in>Pow A. (-1::int) ^ card X) = 0 ^ card A"
    using sum_Pow_power_card[OF assms, of "-1::int"] by simp
  moreover have "A \<noteq> {} \<Longrightarrow> 0 < card A" using assms by (simp add: card_gt_0_iff)
  ultimately show ?thesis by (cases "A = {}") simp_all
qed

text \<open>Summing the sign of the uncovered part over all X between U and N.\<close>

lemma alt_sum_above:
  assumes fin: "finite N" and UN: "U \<subseteq> N"
  shows "(\<Sum>X\<in>Pow N. if U \<subseteq> X then (-1::int) ^ card (N - X) else 0) = (if U = N then 1 else 0)"
proof -
  have "(\<Sum>X\<in>Pow N. if U \<subseteq> X then (-1::int) ^ card (N - X) else 0)
        = (\<Sum>X\<in>{X \<in> Pow N. U \<subseteq> X}. (-1::int) ^ card (N - X))"
    by (rule sum.inter_filter[symmetric]) (simp add: fin)
  also have "{X \<in> Pow N. U \<subseteq> X} = (\<lambda>Y. N - Y) ` Pow (N - U)"
  proof (rule set_eqI)
    fix X
    show "X \<in> {X \<in> Pow N. U \<subseteq> X} \<longleftrightarrow> X \<in> (\<lambda>Y. N - Y) ` Pow (N - U)"
    proof
      assume "X \<in> {X \<in> Pow N. U \<subseteq> X}"
      then have "X = N - (N - X)" "N - X \<in> Pow (N - U)" by auto
      then show "X \<in> (\<lambda>Y. N - Y) ` Pow (N - U)" by blast
    next
      assume "X \<in> (\<lambda>Y. N - Y) ` Pow (N - U)"
      then show "X \<in> {X \<in> Pow N. U \<subseteq> X}" using UN by blast
    qed
  qed
  also have inj: "inj_on (\<lambda>Y. N - Y) (Pow (N - U))"
    unfolding inj_on_def by blast
  have "(\<Sum>X\<in>(\<lambda>Y. N - Y) ` Pow (N - U). (-1::int) ^ card (N - X))
        = (\<Sum>Y\<in>Pow (N - U). (-1::int) ^ card (N - (N - Y)))"
    using sum.reindex[OF inj, of "\<lambda>X. (-1::int) ^ card (N - X)"] by simp
  also have "\<dots> = (\<Sum>Y\<in>Pow (N - U). (-1::int) ^ card Y)"
  proof (rule sum.cong[OF refl])
    fix Y assume "Y \<in> Pow (N - U)"
    then have "N - (N - Y) = Y" by blast
    then show "(-1::int) ^ card (N - (N - Y)) = (-1) ^ card Y" by simp
  qed
  also have "\<dots> = (if N - U = {} then 1 else 0)" using fin by (simp add: alt_sum_Pow)
  also have "(N - U = {}) = (U = N)" using UN by blast
  finally show ?thesis .
qed

section \<open>Lemma 3 of BHK: counting covers by inclusion-exclusion\<close>

definition ktuples :: "'b set set \<Rightarrow> nat \<Rightarrow> 'b set list set" where
  "ktuples F k = {ts. set ts \<subseteq> F \<and> length ts = k}"

lemma finite_ktuples: "finite F \<Longrightarrow> finite (ktuples F k)"
  unfolding ktuples_def by (rule finite_lists_length_eq)

lemma card_ktuples: "finite F \<Longrightarrow> card (ktuples F k) = card F ^ k"
  unfolding ktuples_def by (rule card_lists_length_eq)

theorem count_covers:
  fixes N :: "'b set" and F :: "'b set set"
  assumes finN: "finite N" and FN: "F \<subseteq> Pow N"
  shows "int (card {ts \<in> ktuples F k. \<Union> (set ts) = N})
         = (\<Sum>X\<in>Pow N. (-1) ^ card (N - X) * int (card {S \<in> F. S \<subseteq> X}) ^ k)"
proof -
  have finF: "finite F" using FN finN by (meson finite_Pow_iff finite_subset)
  define T where "T = ktuples F k"
  have finT: "finite T" unfolding T_def by (rule finite_ktuples[OF finF])
  have UN: "\<Union> (set ts) \<subseteq> N" if "ts \<in> T" for ts using that FN unfolding T_def ktuples_def by blast
  \<comment> \<open>The k-tuples inside X are the k-tuples over the members of F inside X.\<close>
  have inside: "int (card {S \<in> F. S \<subseteq> X}) ^ k = (\<Sum>ts\<in>T. if \<Union> (set ts) \<subseteq> X then 1 else 0)" for X
  proof -
    have eq: "{ts \<in> T. \<Union> (set ts) \<subseteq> X} = ktuples {S \<in> F. S \<subseteq> X} k"
      unfolding T_def ktuples_def by blast
    have "card {ts \<in> T. \<Union> (set ts) \<subseteq> X} = card {S \<in> F. S \<subseteq> X} ^ k"
      unfolding eq using finF by (simp add: card_ktuples)
    moreover have "(\<Sum>ts\<in>T. if \<Union> (set ts) \<subseteq> X then 1 else 0)
                   = (\<Sum>ts\<in>{ts \<in> T. \<Union> (set ts) \<subseteq> X}. 1::int)"
      by (rule sum.inter_filter[OF finT, symmetric])
    ultimately show ?thesis by simp
  qed
  have "(\<Sum>X\<in>Pow N. (-1) ^ card (N - X) * int (card {S \<in> F. S \<subseteq> X}) ^ k)
        = (\<Sum>X\<in>Pow N. \<Sum>ts\<in>T. if \<Union> (set ts) \<subseteq> X then (-1::int) ^ card (N - X) else 0)"
    unfolding inside by (simp add: sum_distrib_left if_distrib cong: if_cong)
  also have "\<dots> = (\<Sum>ts\<in>T. \<Sum>X\<in>Pow N. if \<Union> (set ts) \<subseteq> X then (-1::int) ^ card (N - X) else 0)"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>ts\<in>T. if \<Union> (set ts) = N then 1 else 0)"
    using alt_sum_above[OF finN UN] by (intro sum.cong) simp_all
  also have "\<dots> = (\<Sum>ts\<in>{ts \<in> T. \<Union> (set ts) = N}. 1::int)"
    by (rule sum.inter_filter[OF finT, symmetric])
  also have "\<dots> = int (card {ts \<in> T. \<Union> (set ts) = N})" by simp
  finally show ?thesis unfolding T_def by simp
qed

section \<open>Theorem (layer): the case of independent sets\<close>

context fixed_graph
begin

definition indep_in :: "'a set \<Rightarrow> 'a set set" where
  "indep_in X = {S. S \<subseteq> X \<and> is_indep S}"

text \<open>@{term "a_cov k"} is the paper's a_k, with sign (-1)^(n - |X|).\<close>

definition a_cov :: "nat \<Rightarrow> int" where
  "a_cov k = (\<Sum>X\<in>Pow V. (-1) ^ (card V - card X) * int (card (indep_in X)) ^ k)"

theorem a_cov_counts:
  "a_cov k = int (card {ts \<in> ktuples (indep_in V) k. \<Union> (set ts) = V})"
proof -
  have FN: "indep_in V \<subseteq> Pow V" unfolding indep_in_def by blast
  have inX: "{S \<in> indep_in V. S \<subseteq> X} = indep_in X" if "X \<in> Pow V" for X
    using that unfolding indep_in_def by blast
  have sgn: "card (V - X) = card V - card X" if "X \<in> Pow V" for X
    using that finite_V by (simp add: card_Diff_subset finite_subset)
  have "a_cov k = (\<Sum>X\<in>Pow V. (-1) ^ card (V - X) * int (card {S \<in> indep_in V. S \<subseteq> X}) ^ k)"
    unfolding a_cov_def using inX sgn by (intro sum.cong) simp_all
  also have "\<dots> = int (card {ts \<in> ktuples (indep_in V) k. \<Union> (set ts) = V})"
    by (rule count_covers[OF finite_V FN, symmetric])
  finally show ?thesis .
qed

lemma finite_indep_in: "finite (indep_in V)"
  unfolding indep_in_def using finite_V by simp

theorem layer_colorable: "0 < a_cov k \<longleftrightarrow> chromatic_num V \<le> k"
proof -
  define C where "C = {ts \<in> ktuples (indep_in V) k. \<Union> (set ts) = V}"
  have finC: "finite C" unfolding C_def using finite_ktuples[OF finite_indep_in] by simp
  have "0 < a_cov k \<longleftrightarrow> C \<noteq> {}"
    unfolding a_cov_counts C_def[symmetric] using finC by (simp add: card_gt_0_iff)
  also have "\<dots> \<longleftrightarrow> chromatic_num V \<le> k"
  proof
    assume "C \<noteq> {}"
    then obtain ts where "ts \<in> C" by blast
    then have ind: "\<forall>I \<in> set ts. is_indep I" and len: "length ts = k" and cov: "V \<subseteq> \<Union> (set ts)"
      unfolding C_def ktuples_def indep_in_def by auto
    show "chromatic_num V \<le> k" using cover_chromatic[OF subset_refl ind cov] len by simp
  next
    assume le: "chromatic_num V \<le> k"
    obtain Rs where val: "is_valid_coloring V Rs" and len: "length Rs = chromatic_num V"
      using chromatic_num_attained[of V] by blast
    define ts where "ts = Rs @ replicate (k - length Rs) {}"
    have "length ts = k" unfolding ts_def using le len by simp
    moreover have "set ts \<subseteq> indep_in V"
      using val unfolding ts_def indep_in_def is_valid_coloring_def is_indep_def by auto
    moreover have "\<Union> (set ts) = V"
      using val unfolding ts_def is_valid_coloring_def by auto
    ultimately have "ts \<in> C" unfolding C_def ktuples_def by blast
    then show "C \<noteq> {}" by blast
  qed
  finally show ?thesis .
qed

corollary chromatic_from_layers: "chromatic_num V = (LEAST k. 0 < a_cov k)"
  by (rule Least_equality[symmetric]) (simp_all add: layer_colorable)

end

end
