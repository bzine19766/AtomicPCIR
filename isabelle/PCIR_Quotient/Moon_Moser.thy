theory Moon_Moser
  imports Layer_BHK
begin

text \<open>
  Section 4.2 of "Configuration Quotients for Graph Coloring": the bound of Moon and Moser,
  |MIS(G[P])| <= 3^(|P|/3), and the counts behind Lawler's bound: T_Q has at most 2^n states
  and at most (1 + 3^(1/3))^n < 2.4423^n steps.

  Moon-Moser is proved in the cube form |MIS(G[P])|^3 <= 3^|P|, which needs only natural
  numbers, by the standard argument: take v of minimum degree d in G[P]; every maximal
  independent set meets N[v]; removing the closed neighbourhood of a vertex w of N[v]
  leaves at most |P| - (d+1) vertices; and t^3 <= 3^t for every natural number t.
\<close>

lemma cube_le_pow3: "t ^ 3 \<le> (3::nat) ^ t"
proof (cases "t \<le> 2")
  case True
  then have "t = 0 \<or> t = 1 \<or> t = 2" by auto
  then show ?thesis by auto
next
  case False
  then have "3 \<le> t" by simp
  then show ?thesis
  proof (induction t rule: nat_induct_at_least)
    case base
    then show ?case by simp
  next
    case (Suc t)
    have t3: "3 \<le> t" by fact
    have a: "3 * t \<le> t * t" using t3 by simp
    have b: "3 * (t * t) \<le> t * (t * t)" using t3 by simp
    have c: "9 * t \<le> t * (t * t)"
    proof -
      have "9 * t = 3 * (3 * t)" by simp
      also have "\<dots> \<le> 3 * (t * t)" using a by simp
      also have "\<dots> \<le> t * (t * t)" by (rule b)
      finally show ?thesis .
    qed
    have e: "3 * t + 1 \<le> 9 * t" using t3 by simp
    have "(Suc t) ^ 3 = t * (t * t) + 3 * (t * t) + 3 * t + 1"
      by (simp add: power3_eq_cube algebra_simps)
    also have "\<dots> \<le> 3 * (t * (t * t))" using b c e by linarith
    also have "\<dots> = 3 * t ^ 3" by (simp add: power3_eq_cube)
    also have "\<dots> \<le> 3 * 3 ^ t" using Suc.IH by simp
    finally show ?case by simp
  qed
qed

context fixed_graph
begin

section \<open>Theorem (Moon and Moser)\<close>

definition cnbhd :: "'a set \<Rightarrow> 'a \<Rightarrow> 'a set" where
  "cnbhd P w = {u \<in> P. u = w \<or> (w, u) \<in> E}"

definition deg_in :: "'a set \<Rightarrow> 'a \<Rightarrow> nat" where
  "deg_in P w = card {u \<in> P. (w, u) \<in> E}"

lemma card_cnbhd:
  assumes PV: "P \<subseteq> V" and w: "w \<in> P"
  shows "card (cnbhd P w) = Suc (deg_in P w)"
proof -
  have eq: "cnbhd P w = insert w {u \<in> P. (w, u) \<in> E}" unfolding cnbhd_def using w by auto
  have "(w, w) \<notin> E" using irrefl_E by (simp add: irrefl_def)
  then have nw: "w \<notin> {u \<in> P. (w, u) \<in> E}" by simp
  have fP: "finite P" by (rule finite_subset[OF PV finite_V])
  then have fin: "finite {u \<in> P. (w, u) \<in> E}" by simp
  show ?thesis unfolding deg_in_def eq using card_insert_disjoint[OF fin nw] by simp
qed

text \<open>Removing a vertex w of a maximal independent set M leaves a maximal independent set
  of the graph without the closed neighbourhood of w.\<close>

lemma mis_remove_vertex:
  assumes M: "M \<in> MIS_P P" and w: "w \<in> M"
  shows "M - {w} \<in> MIS_P (P - cnbhd P w)"
proof -
  have mi: "is_maximal_indep P M" using M by (simp add: MIS_P_def)
  have MP: "M \<subseteq> P" and ind: "is_indep M" and mx: "\<forall>v \<in> P - M. \<exists>u \<in> M. (u, v) \<in> E"
    using mi unfolding is_maximal_indep_def by simp_all
  have pairs: "\<forall>u\<in>M. \<forall>v\<in>M. u \<noteq> v \<longrightarrow> (u, v) \<notin> E" and MV: "M \<subseteq> V"
    using ind unfolding is_indep_def by simp_all
  have sub: "M - {w} \<subseteq> P - cnbhd P w"
  proof
    fix u assume u: "u \<in> M - {w}"
    then have uM: "u \<in> M" and uw: "u \<noteq> w" by simp_all
    have "(w, u) \<notin> E" using pairs w uM uw by metis
    moreover have "u \<in> P" using MP uM by (rule subsetD)
    ultimately show "u \<in> P - cnbhd P w" using uw by (simp add: cnbhd_def)
  qed
  have ind': "is_indep (M - {w})"
    unfolding is_indep_def
  proof
    show "M - {w} \<subseteq> V" using MV by (rule order_trans[rotated]) simp
    show "\<forall>u\<in>M - {w}. \<forall>v\<in>M - {w}. u \<noteq> v \<longrightarrow> (u, v) \<notin> E" using pairs by simp
  qed
  have mx': "\<forall>v \<in> (P - cnbhd P w) - (M - {w}). \<exists>u \<in> M - {w}. (u, v) \<in> E"
  proof
    fix v assume v: "v \<in> (P - cnbhd P w) - (M - {w})"
    then have vw: "v \<noteq> w" and vE: "(w, v) \<notin> E" and vP: "v \<in> P"
      by (simp_all add: cnbhd_def)
    have vM: "v \<notin> M" using v vw by blast
    have "v \<in> P - M" using vP vM by simp
    then obtain u where uM: "u \<in> M" and uv: "(u, v) \<in> E" using mx by blast
    have "u \<noteq> w" using vE uv by auto
    then show "\<exists>u \<in> M - {w}. (u, v) \<in> E" using uM uv by auto
  qed
  have "M - {w} \<subseteq> P" using sub by auto
  then show ?thesis unfolding MIS_P_def is_maximal_indep_def using sub ind' mx' by simp
qed

lemma finite_MIS_P: "P \<subseteq> V \<Longrightarrow> finite (MIS_P P)"
proof -
  assume "P \<subseteq> V"
  then have "finite (Pow P)" using finite_V finite_subset by blast
  moreover have "MIS_P P \<subseteq> Pow P" unfolding MIS_P_def by blast
  ultimately show "finite (MIS_P P)" by (rule finite_subset[rotated])
qed

theorem moon_moser_cube:
  assumes "P \<subseteq> V"
  shows "card (MIS_P P) ^ 3 \<le> 3 ^ card P"
proof -
  have "finite P" using assms finite_V finite_subset by blast
  then show ?thesis using assms
  proof (induction "card P" arbitrary: P rule: less_induct)
    case less
    show ?case
    proof (cases "P = {}")
      case True
      then show ?thesis by (simp add: MIS_P_empty)
    next
      case False
      note PV = less.prems(2) and finP = less.prems(1)
      \<comment> \<open>A vertex v of minimum degree d.\<close>
      define d where "d = Min (deg_in P ` P)"
      have "d \<in> deg_in P ` P" unfolding d_def using finP False by (intro Min_in) auto
      then obtain v where vP: "v \<in> P" and dv: "deg_in P v = d" by blast
      have dmin: "d \<le> deg_in P w" if "w \<in> P" for w
        unfolding d_def using finP that by (intro Min_le) auto
      define Nv where "Nv = cnbhd P v"
      have NvP: "Nv \<subseteq> P" unfolding Nv_def cnbhd_def by blast
      have cNv: "card Nv = Suc d" unfolding Nv_def using card_cnbhd[OF PV vP] dv by simp
      have finNv: "finite Nv" using NvP finP finite_subset by blast
      have vNv: "v \<in> Nv" unfolding Nv_def cnbhd_def using vP by blast
      \<comment> \<open>Every maximal independent set meets N[v].\<close>
      have cover: "MIS_P P \<subseteq> (\<Union>w\<in>Nv. insert w ` MIS_P (P - cnbhd P w))"
      proof
        fix M assume M: "M \<in> MIS_P P"
        have "\<exists>w \<in> Nv. w \<in> M"
        proof (cases "v \<in> M")
          case True
          then show ?thesis using vNv by blast
        next
          case False
          then have "v \<in> P - M" using vP by blast
          moreover have mxM: "\<forall>x \<in> P - M. \<exists>u \<in> M. (u, x) \<in> E" and MP: "M \<subseteq> P"
            using M by (simp_all add: MIS_P_def is_maximal_indep_def)
          ultimately obtain u where "u \<in> M" and uv: "(u, v) \<in> E" by blast
          have "u \<in> P" using MP \<open>u \<in> M\<close> by (rule subsetD)
          moreover have "(v, u) \<in> E" using sym_E uv by (rule symD)
          ultimately have "u \<in> Nv" unfolding Nv_def cnbhd_def by simp
          then show ?thesis using \<open>u \<in> M\<close> by blast
        qed
        then obtain w where wN: "w \<in> Nv" and wM: "w \<in> M" by blast
        have Mw: "M = insert w (M - {w})" using wM by auto
        have "M \<in> insert w ` MIS_P (P - cnbhd P w)"
          by (subst Mw, rule imageI, rule mis_remove_vertex[OF M wM])
        then show "M \<in> (\<Union>w\<in>Nv. insert w ` MIS_P (P - cnbhd P w))" using wN by (rule UN_I[rotated])
      qed
      define t where "t w = card (MIS_P (P - cnbhd P w))" for w
      have sumb: "card (MIS_P P) \<le> (\<Sum>w\<in>Nv. t w)"
      proof -
        have finU: "finite (\<Union>w\<in>Nv. insert w ` MIS_P (P - cnbhd P w))"
        proof (rule finite_UN_I[OF finNv])
          fix w assume "w \<in> Nv"
          have "P - cnbhd P w \<subseteq> V" using PV by blast
          then show "finite (insert w ` MIS_P (P - cnbhd P w))"
            by (intro finite_imageI finite_MIS_P)
        qed
        have "card (MIS_P P) \<le> card (\<Union>w\<in>Nv. insert w ` MIS_P (P - cnbhd P w))"
          by (rule card_mono[OF finU cover])
        also have "\<dots> \<le> (\<Sum>w\<in>Nv. card (insert w ` MIS_P (P - cnbhd P w)))"
          by (rule card_UN_le[OF finNv])
        also have "\<dots> \<le> (\<Sum>w\<in>Nv. t w)"
          unfolding t_def
        proof (rule sum_mono)
          fix w assume "w \<in> Nv"
          have "P - cnbhd P w \<subseteq> V" using PV by blast
          then show "card (insert w ` MIS_P (P - cnbhd P w)) \<le> card (MIS_P (P - cnbhd P w))"
            by (intro card_image_le finite_MIS_P)
        qed
        finally show ?thesis .
      qed
      \<comment> \<open>Each term is bounded by the induction hypothesis.\<close>
      define B :: nat where "B = 3 ^ (card P - Suc d)"
      have tb: "t w ^ 3 \<le> B" if wN: "w \<in> Nv" for w
      proof -
        have wP: "w \<in> P" using wN NvP by blast
        have Nw: "cnbhd P w \<subseteq> P" unfolding cnbhd_def by blast
        have cNw: "Suc d \<le> card (cnbhd P w)" using card_cnbhd[OF PV wP] dmin[OF wP] by simp
        have wNw: "w \<in> cnbhd P w" unfolding cnbhd_def using wP by blast
        have cP: "card (P - cnbhd P w) = card P - card (cnbhd P w)"
          using Nw finP by (simp add: card_Diff_subset finite_subset)
        have "P - cnbhd P w \<subset> P" using wNw wP by blast
        then have lt: "card (P - cnbhd P w) < card P" by (rule psubset_card_mono[OF finP])
        have "t w ^ 3 \<le> 3 ^ card (P - cnbhd P w)"
        proof -
          have "finite (P - cnbhd P w)" using finP by simp
          moreover have "P - cnbhd P w \<subseteq> V" using PV by blast
          ultimately show ?thesis unfolding t_def by (rule less.hyps[OF lt])
        qed
        also have "\<dots> \<le> B" unfolding B_def cP using cNw by (intro power_increasing) auto
        finally show ?thesis .
      qed
      define m where "m = Max (t ` Nv)"
      have "m \<in> t ` Nv" unfolding m_def using finNv vNv by (intro Max_in) auto
      then have m3: "m ^ 3 \<le> B" using tb by blast
      have tm: "t w \<le> m" if "w \<in> Nv" for w
        unfolding m_def by (rule Max_ge) (use finNv that in simp_all)
      have "(\<Sum>w\<in>Nv. t w) \<le> of_nat (card Nv) * m" by (rule sum_bounded_above[OF tm])
      then have "card (MIS_P P) \<le> Suc d * m" using sumb cNv by simp
      then have "card (MIS_P P) ^ 3 \<le> (Suc d * m) ^ 3" by (rule power_mono) simp
      also have "\<dots> = Suc d ^ 3 * m ^ 3" by (rule power_mult_distrib)
      also have "\<dots> \<le> 3 ^ Suc d * B" using cube_le_pow3[of "Suc d"] m3 by (rule mult_le_mono)
      also have "\<dots> = 3 ^ card P"
      proof -
        have "card Nv \<le> card P" by (rule card_mono[OF finP NvP])
        then have "Suc d \<le> card P" using cNv by simp
        then have "card P = Suc d + (card P - Suc d)" by simp
        then have "(3::nat) ^ card P = 3 ^ Suc d * 3 ^ (card P - Suc d)"
          by (metis power_add)
        then show ?thesis unfolding B_def by simp
      qed
      finally show ?thesis .
    qed
  qed
qed

theorem moon_moser:
  assumes "P \<subseteq> V"
  shows "real (card (MIS_P P)) \<le> root 3 3 ^ card P"
proof -
  have h: "card (MIS_P P) ^ 3 \<le> 3 ^ card P" by (rule moon_moser_cube[OF assms])
  have "real (card (MIS_P P)) ^ 3 = real (card (MIS_P P) ^ 3)" by simp
  also have "\<dots> \<le> real (3 ^ card P)" using h by (simp only: of_nat_le_iff)
  also have "\<dots> = (3::real) ^ card P" by simp
  also have "\<dots> = (root 3 3 ^ 3) ^ card P" by (simp add: real_root_pow_pos2)
  also have "\<dots> = root 3 3 ^ (3 * card P)" by (simp add: power_mult)
  also have "\<dots> = (root 3 3 ^ card P) ^ 3" by (simp add: power_mult[symmetric] mult.commute)
  finally have "real (card (MIS_P P)) ^ Suc 2 \<le> (root 3 3 ^ card P) ^ Suc 2" by simp
  then show ?thesis by (rule power_le_imp_le_base) simp
qed

section \<open>Theorem (Lawler): states and steps of T_Q\<close>

theorem TQ_states: "card ReachQ \<le> 2 ^ card V"
proof -
  have "ReachQ \<subseteq> Pow V" unfolding ReachQ_def using reachA_pool_subset by blast
  then have "card ReachQ \<le> card (Pow V)" using finite_V by (intro card_mono) auto
  then show ?thesis using finite_V by (simp add: card_Pow)
qed

text \<open>A step of T_Q is determined by its source pool and its label.\<close>

definition TQ_steps :: "('a set \<times> 'a set) set" where
  "TQ_steps = {(P, M). P \<in> ReachQ \<and> qstepP P M (P - M)}"

theorem TQ_steps_bound: "real (card TQ_steps) \<le> (1 + root 3 3) ^ card V"
proof -
  have sub: "TQ_steps \<subseteq> Sigma (Pow V) MIS_P"
  proof
    fix x assume "x \<in> TQ_steps"
    then obtain P M where x: "x = (P, M)" and P: "P \<in> ReachQ" and st: "qstepP P M (P - M)"
      unfolding TQ_steps_def by auto
    from P obtain a where a: "a \<in> ReachA" and Pa: "P = fst a" unfolding ReachQ_def by blast
    have PV: "P \<subseteq> V" unfolding Pa by (rule reachA_pool_subset[OF a])
    have "M \<in> MIS_P P" using st by (simp add: qstepP_iff)
    then show "x \<in> Sigma (Pow V) MIS_P" using x PV by simp
  qed
  have fPow: "finite (Pow V)" using finite_V by simp
  have fM: "finite (MIS_P P)" if "P \<in> Pow V" for P using that by (simp add: finite_MIS_P)
  have fin: "finite (Sigma (Pow V) MIS_P)" by (rule finite_SigmaI[OF fPow fM])
  have "card TQ_steps \<le> card (Sigma (Pow V) MIS_P)" by (rule card_mono[OF fin sub])
  also have "\<dots> = (\<Sum>P\<in>Pow V. card (MIS_P P))"
    by (rule card_SigmaI[OF fPow]) (simp add: fM)
  finally have h: "card TQ_steps \<le> (\<Sum>P\<in>Pow V. card (MIS_P P))" .
  have "real (card TQ_steps) \<le> real (\<Sum>P\<in>Pow V. card (MIS_P P))"
    using h by (simp only: of_nat_le_iff)
  also have "\<dots> = (\<Sum>P\<in>Pow V. real (card (MIS_P P)))" by (rule of_nat_sum)
  also have "\<dots> \<le> (\<Sum>P\<in>Pow V. root 3 3 ^ card P)"
    by (intro sum_mono moon_moser) simp
  also have "\<dots> = (1 + root 3 3) ^ card V"
    using finite_V by (rule sum_Pow_power_card)
  finally show ?thesis .
qed

lemma root3_bound: "1 + root 3 3 < (2.4423::real)"
proof -
  have c: "(3::real) < 1.4423 ^ 3" by (simp add: power3_eq_cube)
  have "root 3 (3::real) < root 3 (1.4423 ^ 3)" using c by simp
  also have "root 3 (1.4423 ^ 3) = (1.4423::real)" by (rule real_root_power_cancel) simp_all
  finally show ?thesis by simp
qed

corollary TQ_steps_numeric: "real (card TQ_steps) \<le> 2.4423 ^ card V"
proof -
  have "(1 + root 3 3) ^ card V \<le> (2.4423::real) ^ card V"
    using root3_bound by (intro power_mono) auto
  then show ?thesis using TQ_steps_bound by linarith
qed

end

end
