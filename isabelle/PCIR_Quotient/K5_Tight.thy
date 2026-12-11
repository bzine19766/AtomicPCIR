theory K5_Tight
  imports Byskov "HOL-Library.FuncSet"
begin

text \<open>
  Section 4.3 of "Configuration Quotients for Graph Coloring": for disjoint copies of K5 the
  sum behind Byskov's bound is exactly 5^(n/5) 2^(4n/5) = 80^(n/5).  With m copies, vertex
  5 i + j is vertex j of copy i.
\<close>

locale k5_copies =
  fixes m :: nat
begin

definition KV :: "nat set" where
  "KV = {..<5 * m}"

definition KE :: "(nat \<times> nat) set" where
  "KE = {(u, v). u div 5 = v div 5 \<and> u \<noteq> v}"

definition blk :: "(nat \<Rightarrow> nat) \<Rightarrow> nat set" where
  "blk f = (\<lambda>i. 5 * i + f i) ` {..<m}"

end

sublocale k5_copies \<subseteq> K: fixed_graph KV KE
  by unfold_locales (auto simp: KV_def KE_def sym_def irrefl_def)

context k5_copies
begin

lemma div5 [simp]: "j < 5 \<Longrightarrow> (5 * i + j) div 5 = (i::nat)"
  by simp

lemma mod5 [simp]: "j < 5 \<Longrightarrow> (5 * i + j) mod 5 = (j::nat)"
  by simp

lemma same_vertex:
  assumes "u div 5 = v div 5" "u mod 5 = v mod 5"
  shows "(u::nat) = v"
proof -
  have "u = 5 * (u div 5) + u mod 5" by (simp only: mult_div_mod_eq)
  also have "\<dots> = 5 * (v div 5) + v mod 5" by (simp only: assms)
  also have "\<dots> = v" by (simp only: mult_div_mod_eq)
  finally show ?thesis .
qed

lemma blk_V: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5} \<Longrightarrow> blk f \<subseteq> KV"
proof
  fix u assume f: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}" and "u \<in> blk f"
  then obtain i where i: "i < m" and u: "u = 5 * i + f i" unfolding blk_def by auto
  have "f i < 5" using PiE_mem[OF f] i by auto
  then have "u < 5 * (i + 1)" using u by simp
  also have "\<dots> \<le> 5 * m" using i by simp
  finally show "u \<in> KV" by (simp add: KV_def)
qed

lemma blk_mem: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5} \<Longrightarrow> u \<in> blk f \<longleftrightarrow> u div 5 < m \<and> u mod 5 = f (u div 5)"
proof
  assume f: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}" and "u \<in> blk f"
  then obtain i where i: "i < m" and u: "u = 5 * i + f i" unfolding blk_def by auto
  have "f i < 5" using PiE_mem[OF f] i by auto
  then have "u div 5 = i" "u mod 5 = f i" unfolding u by simp_all
  then show "u div 5 < m \<and> u mod 5 = f (u div 5)" using i by simp
next
  assume h: "u div 5 < m \<and> u mod 5 = f (u div 5)"
  have "5 * (u div 5) + u mod 5 = u" by (rule mult_div_mod_eq)
  then have eq: "u = 5 * (u div 5) + f (u div 5)" using h by linarith
  have im: "u div 5 \<in> {..<m}" using h by simp
  show "u \<in> blk f" unfolding blk_def
  proof (rule image_eqI[where x = "u div 5"])
    show "u = 5 * (u div 5) + f (u div 5)" by (rule eq)
    show "u div 5 \<in> {..<m}" by (rule im)
  qed
qed

lemma blk_self: "i < m \<Longrightarrow> 5 * i + f i \<in> blk f"
  unfolding blk_def by blast

lemma blk_MIS: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5} \<Longrightarrow> blk f \<in> K.MIS_P KV"
proof -
  assume f: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}"
  have sub: "blk f \<subseteq> KV" by (rule blk_V[OF f])
  have ind: "K.is_indep (blk f)" unfolding K.is_indep_def
  proof (intro conjI ballI impI)
    show "blk f \<subseteq> KV" by (rule sub)
    fix u v assume u: "u \<in> blk f" and v: "v \<in> blk f" and ne: "u \<noteq> v"
    show "(u, v) \<notin> KE"
    proof
      assume "(u, v) \<in> KE"
      then have d: "u div 5 = v div 5" by (simp add: KE_def)
      have "u mod 5 = v mod 5" using blk_mem[OF f] u v d by simp
      then show False using same_vertex d ne by blast
    qed
  qed
  have mx: "\<forall>w \<in> KV - blk f. \<exists>u \<in> blk f. (u, w) \<in> KE"
  proof
    fix w assume w: "w \<in> KV - blk f"
    let ?i = "w div 5"
    have i: "?i < m" using w by (auto simp: KV_def)
    have fi: "f ?i < 5" using PiE_mem[OF f] i by auto
    let ?u = "5 * ?i + f ?i"
    have u: "?u \<in> blk f" using blk_self[OF i] .
    have "?u \<noteq> w" using u w by auto
    moreover have "?u div 5 = w div 5" using fi by simp
    ultimately show "\<exists>u \<in> blk f. (u, w) \<in> KE" using u unfolding KE_def by blast
  qed
  show ?thesis unfolding K.MIS_P_def K.is_maximal_indep_def using sub ind mx by blast
qed

lemma MIS_blk:
  assumes M: "M \<in> K.MIS_P KV"
  shows "M \<in> blk ` ({..<m} \<rightarrow>\<^sub>E {..<5})"
proof -
  have sub: "M \<subseteq> KV" and ind: "K.is_indep M" and mx: "\<forall>w \<in> KV - M. \<exists>u \<in> M. (u, w) \<in> KE"
    using M unfolding K.MIS_P_def K.is_maximal_indep_def by auto
  have same: "u = v" if "u \<in> M" "v \<in> M" "u div 5 = v div 5" for u v
    using ind that unfolding K.is_indep_def by (auto simp: KE_def)
  have ex: "\<exists>j<5. 5 * i + j \<in> M" if i: "i < m" for i
  proof (cases "5 * i \<in> M")
    case True
    then show ?thesis by (intro exI[of _ 0]) simp
  next
    case False
    have "5 * i \<in> KV" using i by (simp add: KV_def)
    then obtain u where u: "u \<in> M" "(u, 5 * i) \<in> KE" using mx False by blast
    then have ui: "u div 5 = i" unfolding KE_def by auto
    have "5 * i + u mod 5 = u" using mult_div_mod_eq[of 5 u] ui by simp
    then show ?thesis using u(1) by (intro exI[of _ "u mod 5"]) simp
  qed
  define f where "f i = (if i < m then (SOME j. j < 5 \<and> 5 * i + j \<in> M) else undefined)" for i
  have fs: "f i < 5 \<and> 5 * i + f i \<in> M" if "i < m" for i
    using someI_ex[OF ex[OF that]] that unfolding f_def by simp
  have fP: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}" using fs unfolding f_def by (auto simp: PiE_iff extensional_def)
  have "M = blk f"
  proof
    show "M \<subseteq> blk f"
    proof
      fix u assume u: "u \<in> M"
      let ?i = "u div 5"
      have i: "?i < m" using u sub by (auto simp: KV_def)
      have w: "5 * ?i + f ?i \<in> M" and fi: "f ?i < 5" using fs[OF i] by auto
      have "5 * ?i + f ?i = u" using same[OF w u] fi by simp
      then show "u \<in> blk f" using blk_self[OF i, of f] by simp
    qed
    show "blk f \<subseteq> M" unfolding blk_def using fs by auto
  qed
  then show ?thesis using fP by blast
qed

lemma MIS_eq: "K.MIS_P KV = blk ` ({..<m} \<rightarrow>\<^sub>E {..<5})"
  using MIS_blk blk_MIS by blast

lemma blk_inj: "inj_on blk ({..<m} \<rightarrow>\<^sub>E {..<5})"
proof (rule inj_onI)
  fix f g assume f: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}" and g: "g \<in> {..<m} \<rightarrow>\<^sub>E {..<5}" and e: "blk f = blk g"
  show "f = g"
  proof (rule extensionalityI)
    show "f \<in> extensional {..<m}" "g \<in> extensional {..<m}" using f g by (auto simp: PiE_def)
    fix i assume i: "i \<in> {..<m}"
    have fi: "f i < 5" using PiE_mem[OF f] i by auto
    have "5 * i + f i \<in> blk g" using blk_self[of i f] i e by simp
    then have "(5 * i + f i) mod 5 = g ((5 * i + f i) div 5)" using blk_mem[OF g] by blast
    then show "f i = g i" using fi by simp
  qed
qed

lemma card_blk: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5} \<Longrightarrow> card (blk f) = m"
proof -
  assume f: "f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}"
  have "inj_on (\<lambda>i. 5 * i + f i) {..<m}"
  proof (rule inj_onI)
    fix i i' assume i: "i \<in> {..<m}" and i': "i' \<in> {..<m}" and e: "5 * i + f i = 5 * i' + f i'"
    have fi: "f i < 5" "f i' < 5" using PiE_mem[OF f] i i' by auto
    have "i = (5 * i + f i) div 5" using fi(1) by simp
    also have "\<dots> = (5 * i' + f i') div 5" by (simp only: e)
    also have "\<dots> = i'" using fi(2) by simp
    finally show "i = i'" .
  qed
  then show ?thesis unfolding blk_def by (simp add: card_image)
qed

theorem K5_byskov_sum: "K.byskov_sum = 80 ^ m"
proof -
  have cV: "card KV = 5 * m" by (simp add: KV_def)
  have "K.byskov_sum = (\<Sum>M \<in> blk ` ({..<m} \<rightarrow>\<^sub>E {..<5}). 2 ^ (card KV - card M))"
    unfolding K.byskov_sum_def MIS_eq ..
  also have "\<dots> = (\<Sum>f \<in> {..<m} \<rightarrow>\<^sub>E {..<5}. 2 ^ (card KV - card (blk f)))"
    by (rule sum.reindex[OF blk_inj, unfolded comp_def])
  also have "\<dots> = (\<Sum>f \<in> {..<m} \<rightarrow>\<^sub>E {..<5::nat}. (2::nat) ^ (4 * m))"
    by (rule sum.cong) (simp_all add: card_blk cV)
  also have "\<dots> = 5 ^ m * 2 ^ (4 * m)" by (simp add: card_PiE)
  also have "\<dots> = 80 ^ m"
    by (simp add: power_mult power_mult_distrib[symmetric])
  finally show ?thesis .
qed

theorem K5_tight: "K.byskov_sum = 5 ^ m * 2 ^ (4 * m) \<and> real K.byskov_sum = root 5 80 ^ card KV"
proof
  show "K.byskov_sum = 5 ^ m * 2 ^ (4 * m)"
    by (simp add: K5_byskov_sum power_mult power_mult_distrib[symmetric])
  have "root 5 80 ^ card KV = root 5 80 ^ (5 * m)" by (simp add: KV_def)
  also have "\<dots> = (root 5 80 ^ 5) ^ m" by (simp add: power_mult)
  also have "\<dots> = 80 ^ m" by (simp add: real_root_pow_pos2)
  finally show "real K.byskov_sum = root 5 80 ^ card KV" by (simp add: K5_byskov_sum)
qed

end

end
