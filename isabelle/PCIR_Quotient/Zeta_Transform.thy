theory Zeta_Transform
  imports Main
begin

text \<open>
  Lemma 2 of Bjoerklund, Husfeldt and Koivisto: Yates's method computes the zeta transform
  f^(Y) = sum of f(S) over S \<subseteq> Y, for all Y \<subseteq> {0..<n}, with n * 2^(n-1) additions.

  The table g_i is built from g_(i-1); g_i(Y) adds g_(i-1)(Y - {i}) when i is in Y.  We prove
  that g_n is the zeta transform, and count the additions exactly.  This is the step that
  makes the evaluation of all i(X) in Theorem layer take O*(2^n) operations.
\<close>

text \<open>Elements are the natural numbers below n; layer i handles element i.\<close>

fun zeta_layer :: "(nat set \<Rightarrow> 'r::comm_monoid_add) \<Rightarrow> nat \<Rightarrow> nat set \<Rightarrow> 'r" where
  "zeta_layer f 0 Y = f Y"
| "zeta_layer f (Suc i) Y =
     (if i \<in> Y then zeta_layer f i Y + zeta_layer f i (Y - {i}) else zeta_layer f i Y)"

definition zeta :: "(nat set \<Rightarrow> 'r::comm_monoid_add) \<Rightarrow> nat set \<Rightarrow> 'r" where
  "zeta f Y = (\<Sum>S\<in>Pow Y. f S)"

text \<open>The invariant: after i layers, g_i(Y) sums f over the subsets S of Y that agree with
  Y on the elements i, i+1, ...\<close>

definition agree :: "nat \<Rightarrow> nat set \<Rightarrow> nat set set" where
  "agree i Y = {S. S \<subseteq> Y \<and> Y - S \<subseteq> {..<i}}"

lemma finite_agree: "finite Y \<Longrightarrow> finite (agree i Y)"
  unfolding agree_def by (rule finite_subset[of _ "Pow Y"]) auto

lemma agree_0: "agree 0 Y = {Y}"
  unfolding agree_def by auto

lemma agree_Suc_in:
  assumes "i \<in> Y"
  shows "agree (Suc i) Y = agree i Y \<union> agree i (Y - {i})"
    and "agree i Y \<inter> agree i (Y - {i}) = {}"
proof -
  show "agree (Suc i) Y = agree i Y \<union> agree i (Y - {i})"
  proof (rule set_eqI)
    fix S
    show "S \<in> agree (Suc i) Y \<longleftrightarrow> S \<in> agree i Y \<union> agree i (Y - {i})"
      unfolding agree_def using assms by (cases "i \<in> S") (auto simp: less_Suc_eq)
  qed
  show "agree i Y \<inter> agree i (Y - {i}) = {}"
    unfolding agree_def using assms by auto
qed

lemma agree_Suc_notin:
  assumes "i \<notin> Y"
  shows "agree (Suc i) Y = agree i Y"
  unfolding agree_def using assms by (auto simp: less_Suc_eq)

lemma zeta_layer_agree:
  assumes "finite Y"
  shows "zeta_layer f i Y = (\<Sum>S\<in>agree i Y. f S)"
  using assms
proof (induction i arbitrary: Y)
  case 0
  then show ?case by (simp add: agree_0)
next
  case (Suc i)
  show ?case
  proof (cases "i \<in> Y")
    case True
    have fY: "finite (Y - {i})" using Suc.prems by simp
    have "zeta_layer f (Suc i) Y = (\<Sum>S\<in>agree i Y. f S) + (\<Sum>S\<in>agree i (Y - {i}). f S)"
      using True Suc.IH[OF Suc.prems] Suc.IH[OF fY] by simp
    also have "\<dots> = (\<Sum>S\<in>agree (Suc i) Y. f S)"
      unfolding agree_Suc_in(1)[OF True]
      by (rule sum.union_disjoint[symmetric])
         (use finite_agree Suc.prems fY agree_Suc_in(2)[OF True] in auto)
    finally show ?thesis .
  next
    case False
    then show ?thesis using Suc.IH[OF Suc.prems] by (simp add: agree_Suc_notin)
  qed
qed

theorem yates_correct:
  assumes "Y \<subseteq> {..<n}"
  shows "zeta_layer f n Y = zeta f Y"
proof -
  have fin: "finite Y" using assms finite_subset by blast
  have eq: "agree n Y = Pow Y" unfolding agree_def using assms by blast
  have "zeta_layer f n Y = (\<Sum>S\<in>agree n Y. f S)" by (rule zeta_layer_agree[OF fin])
  then show ?thesis unfolding zeta_def eq .
qed

section \<open>Counting the additions\<close>

text \<open>Layer i performs one addition for each table entry Y that contains i.\<close>

definition additions :: "nat \<Rightarrow> nat" where
  "additions n = (\<Sum>i<n. card {Y \<in> Pow {..<n}. i \<in> Y})"

lemma card_Pow_containing:
  assumes "finite N" "i \<in> N"
  shows "card {Y \<in> Pow N. i \<in> Y} = 2 ^ (card N - 1)"
proof -
  have eq: "{Y \<in> Pow N. i \<in> Y} = insert i ` Pow (N - {i})"
  proof (rule set_eqI)
    fix Y
    show "Y \<in> {Y \<in> Pow N. i \<in> Y} \<longleftrightarrow> Y \<in> insert i ` Pow (N - {i})"
    proof
      assume Y: "Y \<in> {Y \<in> Pow N. i \<in> Y}"
      then have "Y = insert i (Y - {i})" "Y - {i} \<in> Pow (N - {i})" by auto
      then show "Y \<in> insert i ` Pow (N - {i})" by blast
    qed (use assms in auto)
  qed
  have inj: "inj_on (insert i) (Pow (N - {i}))"
  proof (rule inj_onI)
    fix X Z assume X: "X \<in> Pow (N - {i})" and Z: "Z \<in> Pow (N - {i})" and eq: "insert i X = insert i Z"
    have "X = insert i X - {i}" "Z = insert i Z - {i}" using X Z by auto
    then show "X = Z" using eq by simp
  qed
  have "card {Y \<in> Pow N. i \<in> Y} = card (Pow (N - {i}))"
    unfolding eq by (rule card_image[OF inj])
  also have "\<dots> = 2 ^ card (N - {i})" using assms by (simp add: card_Pow)
  also have "card (N - {i}) = card N - 1" using assms by simp
  finally show ?thesis .
qed

theorem yates_additions: "additions n = n * 2 ^ (n - 1)"
proof -
  have "additions n = (\<Sum>i<n. 2 ^ (n - 1))"
    unfolding additions_def
  proof (intro sum.cong refl)
    fix i assume "i \<in> {..<n}"
    then show "card {Y \<in> Pow {..<n}. i \<in> Y} = 2 ^ (n - 1)"
      using card_Pow_containing[of "{..<n}" i] by simp
  qed
  then show ?thesis by simp
qed

end
