theory Byskov
  imports Moon_Moser
begin

text \<open>
  Section 4.3 of "Configuration Quotients for Graph Coloring", Theorem (Byskov's bound),
  after J. M. Byskov, "Enumerating maximal independent sets with applications to graph
  colouring", Oper. Res. Lett. 32 (2004), Theorem 5 and the proof of Theorem 21.

  Byskov's Theorem 5: for every integer d >= 1, the number of maximal independent sets of
  size k in a graph with n vertices is at most d^((d+1)k-n) (d+1)^(n-dk).  We write this
  bound as bc(d)^k * br(d)^n with bc(d) = d^(d+1)/(d+1)^d and br(d) = (d+1)/d, which has
  natural exponents only (lemma bf_paper gives the identity with the paper's form).

  The proof follows Byskov's Algorithm 1: if some vertex v has degree >= d, a k-MIS either
  contains v (and then loses N[v]) or avoids v; otherwise every MIS meets N[v] for v of
  minimum degree, and removing N[w] for w in N[v] removes at least |N[v]| vertices.

  The time bound of the theorem then reduces to the sum, over the MISs I of G, of the
  2^(n-|I|) pools containing I.  With d = 4 for the sizes j >= n/5 and d = 5 below, every
  size contributes at most 80^(n/5), so the sum is at most (n+1) 80^(n/5) < (n+1) 2.4023^n.
\<close>

section \<open>A Bernoulli-type inequality\<close>

lemma bernoulli_shift:
  fixes D :: real
  assumes D: "1 \<le> D"
  shows "D ^ m * (D - (real m + 1)) \<le> (D - 1) ^ (m + 1)"
proof (induction m)
  case 0
  then show ?case by simp
next
  case (Suc m)
  have D1: "0 \<le> D - 1" using D by simp
  have a: "(D - 1) * (D ^ m * (D - (real m + 1))) \<le> (D - 1) * (D - 1) ^ (m + 1)"
    using Suc.IH D1 by (rule mult_left_mono)
  have diff: "(D - 1) * (D ^ m * (D - (real m + 1))) - D ^ Suc m * (D - (real (Suc m) + 1))
              = D ^ m * (real m + 1)"
    by (simp add: algebra_simps)
  have nn: "0 \<le> D ^ m * (real m + 1)" using D by simp
  have b: "D ^ Suc m * (D - (real (Suc m) + 1)) \<le> (D - 1) * (D ^ m * (D - (real m + 1)))"
    using diff nn by linarith
  have "D ^ Suc m * (D - (real (Suc m) + 1)) \<le> (D - 1) * (D - 1) ^ (m + 1)"
    using a b by (rule order_trans[rotated])
  then show ?case by simp
qed

lemma low_branch_ineq:
  assumes a1: "1 \<le> a" and ad: "a \<le> d"
  shows "real a * (real d + 1) ^ (d - a) \<le> real d ^ (d - a + 1)"
proof -
  have "(real d + 1) ^ (d - a) * ((real d + 1) - (real (d - a) + 1)) \<le> ((real d + 1) - 1) ^ (d - a + 1)"
    by (rule bernoulli_shift) simp
  moreover have "(real d + 1) - (real (d - a) + 1) = real a" using ad by (simp add: of_nat_diff)
  ultimately show ?thesis by (simp add: mult.commute)
qed

section \<open>The bound function\<close>

definition bc :: "nat \<Rightarrow> real" where
  "bc d = real d ^ (d + 1) / (real d + 1) ^ d"

definition br :: "nat \<Rightarrow> real" where
  "br d = (real d + 1) / real d"

definition bf :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real" where
  "bf d n k = bc d ^ k * br d ^ n"

lemma bc_pos: "1 \<le> d \<Longrightarrow> 0 < bc d"
  unfolding bc_def by simp

lemma br_pos: "1 \<le> d \<Longrightarrow> 0 < br d"
  unfolding br_def by simp

lemma br_ge1: "1 \<le> d \<Longrightarrow> 1 \<le> br d"
  unfolding br_def by simp

lemma bf_pos: "1 \<le> d \<Longrightarrow> 0 < bf d n k"
  unfolding bf_def using bc_pos br_pos by simp

lemma bf_mono:
  assumes d: "1 \<le> d" and nn: "n \<le> n'"
  shows "bf d n k \<le> bf d n' k"
proof -
  have "br d ^ n \<le> br d ^ n'" by (rule power_increasing[OF nn br_ge1[OF d]])
  moreover have "0 \<le> bc d ^ k" using bc_pos[OF d] by simp
  ultimately show ?thesis unfolding bf_def by (rule mult_left_mono)
qed

lemma bc_br:
  assumes d: "1 \<le> d"
  shows "bc d * br d ^ d = real d"
proof -
  have p1: "(real d + 1) ^ d \<noteq> 0" by simp
  have p2: "real d ^ d \<noteq> 0" using d by simp
  have "bc d * br d ^ d = (real d ^ (d + 1) / (real d + 1) ^ d) * ((real d + 1) ^ d / real d ^ d)"
    unfolding bc_def br_def by (simp add: power_divide)
  also have "\<dots> = (real d * real d ^ d) / real d ^ d" using p1 by simp
  also have "\<dots> = real d" using p2 by simp
  finally show ?thesis .
qed

text \<open>Byskov's bound in the paper's form, with the denominators cleared:
  bf(d,n,k) d^n (d+1)^(dk) = d^((d+1)k) (d+1)^n, i.e. bf(d,n,k) = d^((d+1)k-n) (d+1)^(n-dk).\<close>

lemma bf_paper:
  assumes d: "1 \<le> d"
  shows "bf d n k * (real d ^ n * (real d + 1) ^ (d * k)) = real d ^ ((d + 1) * k) * (real d + 1) ^ n"
proof -
  have p1: "(real d + 1) ^ (d * k) \<noteq> 0" by simp
  have p2: "real d ^ n \<noteq> 0" using d by simp
  have e1: "(real d ^ (d + 1)) ^ k = real d ^ ((d + 1) * k)" by (simp only: power_mult)
  have e2: "((real d + 1) ^ d) ^ k = (real d + 1) ^ (d * k)" by (simp only: power_mult)
  have "bc d ^ k = (real d ^ (d + 1)) ^ k / ((real d + 1) ^ d) ^ k"
    unfolding bc_def by (rule power_divide)
  then have "bc d ^ k = real d ^ ((d + 1) * k) / (real d + 1) ^ (d * k)" by (simp only: e1 e2)
  moreover have "br d ^ n = (real d + 1) ^ n / real d ^ n"
    unfolding br_def by (simp add: power_divide)
  ultimately show ?thesis unfolding bf_def using p1 p2 d by simp
qed

lemma bf_high:
  assumes d: "1 \<le> d"
  shows "bf d m k + bf d (m + d) (Suc k) = bf d (m + d + 1) (Suc k)"
proof -
  define X where "X = bc d ^ k * br d ^ m"
  have e: "bc d * br d ^ d = real d" by (rule bc_br[OF d])
  have dr: "real d * br d = real d + 1" unfolding br_def using d by simp
  have h1: "bf d (m + d) (Suc k) = X * (bc d * br d ^ d)"
    unfolding bf_def X_def by (simp add: power_add mult_ac)
  have h2: "bf d (m + d + 1) (Suc k) = X * (bc d * br d ^ d) * br d"
    unfolding bf_def X_def by (simp add: power_add mult_ac)
  have "bf d m k + bf d (m + d) (Suc k) = X * (real d + 1)"
    unfolding h1 e by (simp add: bf_def X_def algebra_simps)
  also have "\<dots> = X * (real d * br d)" by (simp add: dr)
  also have "\<dots> = bf d (m + d + 1) (Suc k)" unfolding h2 e by (simp add: mult_ac)
  finally show ?thesis .
qed

lemma bf_low:
  assumes d: "1 \<le> d" and a1: "1 \<le> a" and ad: "a \<le> d"
  shows "real a * bf d m k \<le> bf d (m + a) (Suc k)"
proof -
  define t where "t = d - a"
  have dt: "a + t = d" unfolding t_def using ad by simp
  have dpos: "0 < real d" using d by simp
  have h: "real a * (real d + 1) ^ t \<le> real d ^ (t + 1)"
    unfolding t_def by (rule low_branch_ineq[OF a1 ad])
  have "real a * br d ^ t = real a * (real d + 1) ^ t / real d ^ t"
    unfolding br_def by (simp add: power_divide)
  also have "\<dots> \<le> real d ^ (t + 1) / real d ^ t"
    by (rule divide_right_mono[OF h]) simp
  also have "\<dots> = real d" using dpos by simp
  also have "\<dots> = bc d * br d ^ a * br d ^ t"
    using bc_br[OF d] dt by (simp add: power_add[symmetric] mult.assoc)
  finally have "real a * br d ^ t \<le> (bc d * br d ^ a) * br d ^ t" .
  then have key: "real a \<le> bc d * br d ^ a"
    by (rule mult_right_le_imp_le) (simp add: br_pos[OF d])
  have "real a * bf d m k = bf d m k * real a" by simp
  also have "\<dots> \<le> bf d m k * (bc d * br d ^ a)"
    using key less_imp_le[OF bf_pos[OF d]] by (rule mult_left_mono)
  also have "\<dots> = bf d (m + a) (Suc k)"
    unfolding bf_def by (simp add: power_add mult_ac)
  finally show ?thesis .
qed

context fixed_graph
begin

section \<open>Theorem 5 of Byskov: maximal independent sets of size k\<close>

definition kmis :: "'a set \<Rightarrow> nat \<Rightarrow> 'a set set" where
  "kmis S k = {M \<in> MIS_P S. card M = k}"

lemma finite_kmis:
  assumes "S \<subseteq> V"
  shows "finite (kmis S k)"
proof -
  have "kmis S k \<subseteq> MIS_P S" unfolding kmis_def by blast
  then show ?thesis using finite_MIS_P[OF assms] by (rule finite_subset)
qed

lemma mis_exclude:
  assumes M: "M \<in> MIS_P S" and v: "v \<notin> M"
  shows "M \<in> MIS_P (S - {v})"
proof -
  have mi: "is_maximal_indep S M" using M by (simp add: MIS_P_def)
  have MS: "M \<subseteq> S" and ind: "is_indep M" and mx: "\<forall>x \<in> S - M. \<exists>u \<in> M. (u, x) \<in> E"
    using mi unfolding is_maximal_indep_def by simp_all
  have sub: "M \<subseteq> S - {v}" using MS v by blast
  have mx': "\<forall>x \<in> (S - {v}) - M. \<exists>u \<in> M. (u, x) \<in> E" using mx by blast
  show ?thesis unfolding MIS_P_def is_maximal_indep_def using sub ind mx' by simp
qed

lemma mis_meets_cnbhd:
  assumes M: "M \<in> MIS_P S" and vS: "v \<in> S"
  shows "\<exists>w \<in> cnbhd S v. w \<in> M"
proof (cases "v \<in> M")
  case True
  moreover have "v \<in> cnbhd S v" unfolding cnbhd_def using vS by simp
  ultimately show ?thesis by blast
next
  case False
  then have vSM: "v \<in> S - M" using vS by simp
  have mxM: "\<forall>x \<in> S - M. \<exists>u \<in> M. (u, x) \<in> E" and MS: "M \<subseteq> S"
    using M by (simp_all add: MIS_P_def is_maximal_indep_def)
  obtain u where uM: "u \<in> M" and uv: "(u, v) \<in> E" using mxM vSM by blast
  have "u \<in> S" using MS uM by (rule subsetD)
  moreover have "(v, u) \<in> E" using sym_E uv by (rule symD)
  ultimately have "u \<in> cnbhd S v" unfolding cnbhd_def by simp
  then show ?thesis using uM by blast
qed

lemma card_remove:
  assumes M: "M \<in> MIS_P S" and SV: "S \<subseteq> V" and w: "w \<in> M"
  shows "card (M - {w}) = card M - 1"
  using w by (simp add: card_Diff_singleton)

lemma kmis_high:
  assumes vS: "v \<in> S" and SV: "S \<subseteq> V"
  shows "card (kmis S (Suc k)) \<le> card (kmis (S - cnbhd S v) k) + card (kmis (S - {v}) (Suc k))"
proof -
  let ?A = "kmis (S - cnbhd S v) k"
  let ?B = "kmis (S - {v}) (Suc k)"
  have sub: "kmis S (Suc k) \<subseteq> insert v ` ?A \<union> ?B"
  proof
    fix M assume "M \<in> kmis S (Suc k)"
    then have M: "M \<in> MIS_P S" and cM: "card M = Suc k" by (simp_all add: kmis_def)
    show "M \<in> insert v ` ?A \<union> ?B"
    proof (cases "v \<in> M")
      case True
      have "M - {v} \<in> MIS_P (S - cnbhd S v)" by (rule mis_remove_vertex[OF M True])
      moreover have "card (M - {v}) = k" using card_remove[OF M SV True] cM by simp
      ultimately have inA: "M - {v} \<in> ?A" by (simp add: kmis_def)
      have Mv: "M = insert v (M - {v})" using True by auto
      have "M \<in> insert v ` ?A" by (subst Mv, rule imageI, rule inA)
      then show ?thesis by (rule UnI1)
    next
      case False
      have "M \<in> ?B" using mis_exclude[OF M False] cM by (simp add: kmis_def)
      then show ?thesis by (rule UnI2)
    qed
  qed
  have fA: "finite ?A" by (rule finite_kmis) (use SV in blast)
  have fB: "finite ?B" by (rule finite_kmis) (use SV in blast)
  have "card (kmis S (Suc k)) \<le> card (insert v ` ?A \<union> ?B)"
    by (rule card_mono[OF finite_UnI[OF finite_imageI[OF fA] fB] sub])
  also have "\<dots> \<le> card (insert v ` ?A) + card ?B" by (rule card_Un_le)
  also have "\<dots> \<le> card ?A + card ?B" using card_image_le[OF fA, of "insert v"] by simp
  finally show ?thesis .
qed

lemma kmis_low:
  assumes vS: "v \<in> S" and SV: "S \<subseteq> V"
  shows "card (kmis S (Suc k)) \<le> (\<Sum>w\<in>cnbhd S v. card (kmis (S - cnbhd S w) k))"
proof -
  have sub: "kmis S (Suc k) \<subseteq> (\<Union>w\<in>cnbhd S v. insert w ` kmis (S - cnbhd S w) k)"
  proof
    fix M assume "M \<in> kmis S (Suc k)"
    then have M: "M \<in> MIS_P S" and cM: "card M = Suc k" by (simp_all add: kmis_def)
    obtain w where wN: "w \<in> cnbhd S v" and wM: "w \<in> M" using mis_meets_cnbhd[OF M vS] by blast
    have "M - {w} \<in> MIS_P (S - cnbhd S w)" by (rule mis_remove_vertex[OF M wM])
    moreover have "card (M - {w}) = k" using card_remove[OF M SV wM] cM by simp
    ultimately have inA: "M - {w} \<in> kmis (S - cnbhd S w) k" by (simp add: kmis_def)
    have Mw: "M = insert w (M - {w})" using wM by auto
    have "M \<in> insert w ` kmis (S - cnbhd S w) k" by (subst Mw, rule imageI, rule inA)
    then show "M \<in> (\<Union>w\<in>cnbhd S v. insert w ` kmis (S - cnbhd S w) k)" using wN by (rule UN_I[rotated])
  qed
  have NS: "cnbhd S v \<subseteq> S" unfolding cnbhd_def by blast
  have fN: "finite (cnbhd S v)" using NS SV finite_V by (meson finite_subset)
  have fK: "finite (kmis (S - cnbhd S w) k)" for w by (rule finite_kmis) (use SV in blast)
  have fU: "finite (\<Union>w\<in>cnbhd S v. insert w ` kmis (S - cnbhd S w) k)"
    by (rule finite_UN_I[OF fN]) (rule finite_imageI[OF fK])
  have "card (kmis S (Suc k)) \<le> card (\<Union>w\<in>cnbhd S v. insert w ` kmis (S - cnbhd S w) k)"
    by (rule card_mono[OF fU sub])
  also have "\<dots> \<le> (\<Sum>w\<in>cnbhd S v. card (insert w ` kmis (S - cnbhd S w) k))"
    by (rule card_UN_le[OF fN])
  also have "\<dots> \<le> (\<Sum>w\<in>cnbhd S v. card (kmis (S - cnbhd S w) k))"
    by (rule sum_mono) (rule card_image_le[OF fK])
  finally show ?thesis .
qed

theorem byskov_kmis:
  assumes SV: "S \<subseteq> V" and d: "1 \<le> d"
  shows "real (card (kmis S k)) \<le> bf d (card S) k"
proof -
  have "finite S" using SV finite_V by (rule finite_subset)
  then show ?thesis using SV
  proof (induction "card S" arbitrary: S k rule: less_induct)
    case less
    note finS = less.prems(1) and SV = less.prems(2)
    show ?case
    proof (cases k)
      case 0
      have sub: "kmis S 0 \<subseteq> {{}}"
      proof
        fix M assume "M \<in> kmis S 0"
        then have MS: "M \<subseteq> S" and c: "card M = 0" by (simp_all add: kmis_def MIS_P_def)
        have "finite M" using finS MS by (rule finite_subset[rotated])
        then show "M \<in> {{}}" using c by simp
      qed
      have "card (kmis S 0) \<le> card {{}::'a set}" by (rule card_mono[OF _ sub]) simp
      then have c1: "real (card (kmis S 0)) \<le> 1" by simp
      have "1 \<le> br d ^ card S" by (rule one_le_power[OF br_ge1[OF d]])
      then have "1 \<le> bf d (card S) 0" unfolding bf_def by simp
      then show ?thesis using c1 0 by simp
    next
      case (Suc k')
      show ?thesis
      proof (cases "S = {}")
        case True
        have "kmis S k = {}" unfolding kmis_def True Suc MIS_P_empty by simp
        then show ?thesis using less_imp_le[OF bf_pos[OF d]] by simp
      next
        case False
        show ?thesis
        proof (cases "\<exists>v\<in>S. d \<le> deg_in S v")
          case True
          then obtain v where vS: "v \<in> S" and dv: "d \<le> deg_in S v" by blast
          let ?A = "S - cnbhd S v"
          have NS: "cnbhd S v \<subseteq> S" unfolding cnbhd_def by blast
          have cN: "card (cnbhd S v) = Suc (deg_in S v)" by (rule card_cnbhd[OF SV vS])
          have cA: "card ?A = card S - Suc (deg_in S v)"
            using card_Diff_subset[OF finite_subset[OF NS finS] NS] cN by simp
          have le: "Suc (deg_in S v) \<le> card S" using card_mono[OF finS NS] cN by simp
          have ltA: "card ?A < card S" using cA le by arith
          have ltB: "card (S - {v}) < card S" by (rule card_Diff1_less[OF finS vS])
          have fA: "finite ?A" using finS by simp
          have AV: "?A \<subseteq> V" using SV by blast
          have fB: "finite (S - {v})" using finS by simp
          have BV: "S - {v} \<subseteq> V" using SV by blast
          have IH1: "real (card (kmis ?A k')) \<le> bf d (card ?A) k'"
            by (rule less.hyps[OF ltA fA AV])
          have IH2: "real (card (kmis (S - {v}) (Suc k'))) \<le> bf d (card (S - {v})) (Suc k')"
            by (rule less.hyps[OF ltB fB BV])
          define m where "m = card S - Suc d"
          have Sm: "card S = m + d + 1" using le dv unfolding m_def by arith
          have "card ?A \<le> m" using cA dv Sm by arith
          then have b1: "bf d (card ?A) k' \<le> bf d m k'" by (rule bf_mono[OF d])
          have b2: "card (S - {v}) = m + d" using vS Sm by (simp add: card_Diff_singleton)
          have hc: "card (kmis S (Suc k')) \<le> card (kmis ?A k') + card (kmis (S - {v}) (Suc k'))"
            by (rule kmis_high[OF vS SV])
          have "real (card (kmis S (Suc k'))) \<le> real (card (kmis ?A k')) + real (card (kmis (S - {v}) (Suc k')))"
            using hc by (simp only: of_nat_add[symmetric] of_nat_le_iff)
          also have "\<dots> \<le> bf d m k' + bf d (m + d) (Suc k')" using IH1 b1 IH2 b2 by simp
          also have "\<dots> = bf d (m + d + 1) (Suc k')" by (rule bf_high[OF d])
          finally show ?thesis using Sm Suc by simp
        next
          case False
          then have small: "deg_in S w < d" if "w \<in> S" for w using that by (simp add: not_le)
          define dm where "dm = Min (deg_in S ` S)"
          have "dm \<in> deg_in S ` S" unfolding dm_def using finS \<open>S \<noteq> {}\<close> by (intro Min_in) simp_all
          then obtain v where vS: "v \<in> S" and dvm: "deg_in S v = dm" by blast
          have dmin: "dm \<le> deg_in S w" if "w \<in> S" for w
            unfolding dm_def using finS that by (intro Min_le) simp_all
          define a where "a = card (cnbhd S v)"
          have aS: "a = Suc (deg_in S v)" unfolding a_def by (rule card_cnbhd[OF SV vS])
          have a1: "1 \<le> a" using aS by simp
          have ad: "a \<le> d" using aS small[OF vS] by arith
          have NS: "cnbhd S v \<subseteq> S" unfolding cnbhd_def by blast
          have aleS: "a \<le> card S" unfolding a_def by (rule card_mono[OF finS NS])
          have each: "real (card (kmis (S - cnbhd S w) k')) \<le> bf d (card S - a) k'"
            if wN: "w \<in> cnbhd S v" for w
          proof -
            have wS: "w \<in> S" using wN NS by blast
            have NwS: "cnbhd S w \<subseteq> S" unfolding cnbhd_def by blast
            have cNw: "card (cnbhd S w) = Suc (deg_in S w)" by (rule card_cnbhd[OF SV wS])
            have aw: "a \<le> card (cnbhd S w)" using cNw aS dmin[OF wS] dvm by arith
            have cD: "card (S - cnbhd S w) = card S - card (cnbhd S w)"
              by (rule card_Diff_subset[OF finite_subset[OF NwS finS] NwS])
            have wNw: "w \<in> cnbhd S w" unfolding cnbhd_def using wS by simp
            have "S - cnbhd S w \<subset> S" using wNw wS by blast
            then have lt: "card (S - cnbhd S w) < card S" by (rule psubset_card_mono[OF finS])
            have fD: "finite (S - cnbhd S w)" using finS by simp
            have DV: "S - cnbhd S w \<subseteq> V" using SV by blast
            have "real (card (kmis (S - cnbhd S w) k')) \<le> bf d (card (S - cnbhd S w)) k'"
              by (rule less.hyps[OF lt fD DV])
            also have "\<dots> \<le> bf d (card S - a) k'"
              by (rule bf_mono[OF d]) (use cD aw in arith)
            finally show ?thesis .
          qed
          have hc: "card (kmis S (Suc k')) \<le> (\<Sum>w\<in>cnbhd S v. card (kmis (S - cnbhd S w) k'))"
            by (rule kmis_low[OF vS SV])
          have "real (card (kmis S (Suc k'))) \<le> real (\<Sum>w\<in>cnbhd S v. card (kmis (S - cnbhd S w) k'))"
            using hc by (simp only: of_nat_le_iff)
          also have "\<dots> = (\<Sum>w\<in>cnbhd S v. real (card (kmis (S - cnbhd S w) k')))"
            by (rule of_nat_sum)
          also have "\<dots> \<le> of_nat (card (cnbhd S v)) * bf d (card S - a) k'"
            by (rule sum_bounded_above) (rule each)
          also have "\<dots> = real a * bf d (card S - a) k'" unfolding a_def by simp
          also have "\<dots> \<le> bf d (card S - a + a) (Suc k')" by (rule bf_low[OF d a1 ad])
          also have "\<dots> = bf d (card S) (Suc k')" using aleS by simp
          finally show ?thesis using Suc by simp
        qed
      qed
    qed
  qed
qed

section \<open>Theorem (Byskov's bound): the steps of the layered exploration of T_R\<close>

text \<open>The layered exploration of T_R, for each MIS I of G, visits the pools P with
  I \<subseteq> P \<subseteq> V.  These pairs are counted below.\<close>

lemma card_supersets:
  assumes IV: "I \<subseteq> V"
  shows "card {P. P \<subseteq> V \<and> I \<subseteq> P} = 2 ^ (card V - card I)"
proof -
  have eq: "{P. P \<subseteq> V \<and> I \<subseteq> P} = (\<lambda>Q. Q \<union> I) ` Pow (V - I)"
  proof (rule set_eqI)
    fix P
    show "P \<in> {P. P \<subseteq> V \<and> I \<subseteq> P} \<longleftrightarrow> P \<in> (\<lambda>Q. Q \<union> I) ` Pow (V - I)"
    proof
      assume "P \<in> {P. P \<subseteq> V \<and> I \<subseteq> P}"
      then have PV: "P \<subseteq> V" and IP: "I \<subseteq> P" by simp_all
      have "P = (P - I) \<union> I" using IP by blast
      moreover have "P - I \<in> Pow (V - I)" using PV by blast
      ultimately show "P \<in> (\<lambda>Q. Q \<union> I) ` Pow (V - I)" by (rule image_eqI)
    next
      assume "P \<in> (\<lambda>Q. Q \<union> I) ` Pow (V - I)"
      then obtain Q where "Q \<subseteq> V - I" and "P = Q \<union> I" by blast
      then show "P \<in> {P. P \<subseteq> V \<and> I \<subseteq> P}" using IV by blast
    qed
  qed
  have inj: "inj_on (\<lambda>Q. Q \<union> I) (Pow (V - I))"
  proof (rule inj_onI)
    fix Q1 Q2 assume Q1: "Q1 \<in> Pow (V - I)" and Q2: "Q2 \<in> Pow (V - I)" and e: "Q1 \<union> I = Q2 \<union> I"
    have "Q1 = (Q1 \<union> I) - I" using Q1 by blast
    also have "\<dots> = (Q2 \<union> I) - I" using e by simp
    also have "\<dots> = Q2" using Q2 by blast
    finally show "Q1 = Q2" .
  qed
  have fI: "finite I" using IV finite_V by (rule finite_subset)
  have "card {P. P \<subseteq> V \<and> I \<subseteq> P} = card (Pow (V - I))" unfolding eq by (rule card_image[OF inj])
  also have "\<dots> = 2 ^ card (V - I)" using finite_V by (simp add: card_Pow)
  also have "card (V - I) = card V - card I" by (rule card_Diff_subset[OF fI IV])
  finally show ?thesis .
qed

definition layer_steps :: "('a set \<times> 'a set) set" where
  "layer_steps = {(I, P). I \<in> MIS_P V \<and> P \<subseteq> V \<and> I \<subseteq> P}"

definition byskov_sum :: nat where
  "byskov_sum = (\<Sum>I\<in>MIS_P V. 2 ^ (card V - card I))"

lemma MIS_V_sub: "I \<in> MIS_P V \<Longrightarrow> I \<subseteq> V"
  by (simp add: MIS_P_def)

theorem card_layer_steps: "card layer_steps = byskov_sum"
proof -
  have eq: "layer_steps = Sigma (MIS_P V) (\<lambda>I. {P. P \<subseteq> V \<and> I \<subseteq> P})"
    unfolding layer_steps_def by auto
  have fM: "finite (MIS_P V)" by (rule finite_MIS_P) simp
  have fP: "finite {P. P \<subseteq> V \<and> I \<subseteq> P}" for I
    by (rule finite_subset[of _ "Pow V"]) (use finite_V in auto)
  have "card layer_steps = (\<Sum>I\<in>MIS_P V. card {P. P \<subseteq> V \<and> I \<subseteq> P})"
    unfolding eq by (rule card_SigmaI[OF fM]) (simp add: fP)
  also have "\<dots> = byskov_sum"
    unfolding byskov_sum_def by (rule sum.cong[OF refl]) (simp add: card_supersets MIS_V_sub)
  finally show ?thesis .
qed

lemma byskov_sum_by_size:
  "byskov_sum = (\<Sum>j\<le>card V. card (kmis V j) * 2 ^ (card V - j))"
proof -
  have fM: "finite (MIS_P V)" by (rule finite_MIS_P) simp
  have img: "card ` MIS_P V \<subseteq> {..card V}"
  proof
    fix c assume "c \<in> card ` MIS_P V"
    then obtain I where I: "I \<in> MIS_P V" and c: "c = card I" by blast
    have "card I \<le> card V" by (rule card_mono[OF finite_V MIS_V_sub[OF I]])
    then show "c \<in> {..card V}" using c by simp
  qed
  have "byskov_sum = (\<Sum>j\<le>card V. \<Sum>I\<in>{I. I \<in> MIS_P V \<and> card I = j}. 2 ^ (card V - card I))"
    unfolding byskov_sum_def by (rule sum.group[OF fM finite_atMost img, symmetric])
  also have "\<dots> = (\<Sum>j\<le>card V. card (kmis V j) * 2 ^ (card V - j))"
  proof (rule sum.cong[OF refl])
    fix j
    have "(\<Sum>I\<in>{I. I \<in> MIS_P V \<and> card I = j}. (2::nat) ^ (card V - card I))
          = (\<Sum>I\<in>kmis V j. 2 ^ (card V - j))"
      unfolding kmis_def by (rule sum.cong) auto
    also have "\<dots> = card (kmis V j) * 2 ^ (card V - j)" by simp
    finally show "(\<Sum>I\<in>{I. I \<in> MIS_P V \<and> card I = j}. 2 ^ (card V - card I))
                  = card (kmis V j) * 2 ^ (card V - j)" .
  qed
  finally show ?thesis .
qed

lemma bf_times_pow2:
  assumes "j \<le> n" "1 \<le> d"
  shows "bf d n j * 2 ^ (n - j) = (bc d / 2) ^ j * (2 * br d) ^ n"
proof -
  have "(2::real) ^ (n - j) = 2 ^ n / 2 ^ j" using assms(1) by (simp add: power_diff)
  then show ?thesis unfolding bf_def by (simp add: power_divide power_mult_distrib)
qed

lemma c4: "bc 4 / 2 = 512 / 625" and r4: "2 * br 4 = 5 / 2"
  and c5: "bc 5 / 2 = 15625 / 15552" and r5: "2 * br 5 = 12 / 5"
  by (simp_all add: bc_def br_def)

lemma pow5_bound:
  fixes q R X :: real
  assumes X0: "0 \<le> X" and XY: "X \<le> q ^ j * R ^ n" and qq: "q ^ (j * 5) \<le> q ^ n"
    and e: "q * R ^ 5 = 80" and R0: "0 \<le> R"
  shows "X ^ 5 \<le> 80 ^ n"
proof -
  have e1: "(q ^ j) ^ 5 = q ^ (j * 5)" by (simp only: power_mult)
  have e2: "(R ^ n) ^ 5 = (R ^ 5) ^ n" by (simp only: power_mult[symmetric] mult.commute)
  have "X ^ 5 \<le> (q ^ j * R ^ n) ^ 5" using XY X0 by (rule power_mono)
  also have "\<dots> = q ^ (j * 5) * (R ^ 5) ^ n" by (simp only: power_mult_distrib e1 e2)
  also have "\<dots> \<le> q ^ n * (R ^ 5) ^ n" by (rule mult_right_mono[OF qq]) (simp add: R0)
  also have "\<dots> = (q * R ^ 5) ^ n" by (rule power_mult_distrib[symmetric])
  also have "\<dots> = 80 ^ n" by (simp only: e)
  finally show ?thesis .
qed

lemma size_term_bound:
  assumes jn: "j \<le> card V"
  shows "real (card (kmis V j)) * 2 ^ (card V - j) \<le> root 5 80 ^ card V"
proof -
  let ?n = "card V"
  let ?X = "real (card (kmis V j)) * 2 ^ (?n - j)"
  have X0: "0 \<le> ?X" by simp
  have key: "?X ^ 5 \<le> 80 ^ ?n"
  proof (cases "?n \<le> 5 * j")
    case True
    have "?X \<le> bf 4 ?n j * 2 ^ (?n - j)"
      using byskov_kmis[OF subset_refl, of 4 j] by (intro mult_right_mono) simp_all
    also have "\<dots> = (bc 4 / 2) ^ j * (2 * br 4) ^ ?n" by (rule bf_times_pow2[OF jn]) simp
    also have "\<dots> = (512 / 625) ^ j * (5 / 2) ^ ?n" by (simp only: c4 r4)
    finally have Y: "?X \<le> (512 / 625) ^ j * (5 / 2) ^ ?n" .
    have qq: "(512 / 625::real) ^ (j * 5) \<le> (512 / 625) ^ ?n"
      using True by (intro power_decreasing) simp_all
    show ?thesis by (rule pow5_bound[OF X0 Y qq]) (simp_all add: power_divide)
  next
    case False
    have "?X \<le> bf 5 ?n j * 2 ^ (?n - j)"
      using byskov_kmis[OF subset_refl, of 5 j] by (intro mult_right_mono) simp_all
    also have "\<dots> = (bc 5 / 2) ^ j * (2 * br 5) ^ ?n" by (rule bf_times_pow2[OF jn]) simp
    also have "\<dots> = (15625 / 15552) ^ j * (12 / 5) ^ ?n" by (simp only: c5 r5)
    finally have Y: "?X \<le> (15625 / 15552) ^ j * (12 / 5) ^ ?n" .
    have qq: "(15625 / 15552::real) ^ (j * 5) \<le> (15625 / 15552) ^ ?n"
      using False by (intro power_increasing) simp_all
    show ?thesis by (rule pow5_bound[OF X0 Y qq]) (simp_all add: power_divide)
  qed
  have r: "(root 5 80 ^ ?n) ^ 5 = (80::real) ^ ?n"
  proof -
    have "(root 5 80 ^ ?n) ^ 5 = (root 5 80 ^ 5) ^ ?n" by (simp only: power_mult[symmetric] mult.commute)
    also have "root 5 80 ^ 5 = (80::real)" by (rule real_root_pow_pos2) simp_all
    finally show ?thesis .
  qed
  have "?X ^ Suc 4 \<le> (root 5 80 ^ ?n) ^ Suc 4" using key r by simp
  then show ?thesis by (rule power_le_imp_le_base) simp
qed

theorem byskov_sum_bound: "real byskov_sum \<le> real (card V + 1) * root 5 80 ^ card V"
proof -
  have "real byskov_sum = (\<Sum>j\<le>card V. real (card (kmis V j)) * 2 ^ (card V - j))"
    unfolding byskov_sum_by_size by simp
  also have "\<dots> \<le> (\<Sum>j\<le>card V. root 5 80 ^ card V)"
    by (rule sum_mono) (rule size_term_bound, simp)
  also have "\<dots> = real (card V + 1) * root 5 80 ^ card V" by simp
  finally show ?thesis .
qed

lemma root5_80: "root 5 80 < (2.4023::real)"
proof -
  have c: "(80::real) < 2.4023 ^ 5" by (simp add: power_divide)
  have "root 5 (80::real) < root 5 (2.4023 ^ 5)" using c by simp
  also have "root 5 (2.4023 ^ 5) = (2.4023::real)" by (rule real_root_power_cancel) simp_all
  finally show ?thesis .
qed

corollary byskov_bound: "real (card layer_steps) \<le> real (card V + 1) * 2.4023 ^ card V"
proof -
  have "root 5 80 ^ card V \<le> (2.4023::real) ^ card V"
    using root5_80 by (intro power_mono) simp_all
  then have m: "real (card V + 1) * root 5 80 ^ card V \<le> real (card V + 1) * 2.4023 ^ card V"
    by (rule mult_left_mono) simp
  have "real (card layer_steps) = real byskov_sum" by (simp only: card_layer_steps)
  also have "\<dots> \<le> real (card V + 1) * root 5 80 ^ card V" by (rule byskov_sum_bound)
  also have "\<dots> \<le> real (card V + 1) * 2.4023 ^ card V" by (rule m)
  finally show ?thesis .
qed

end

end
