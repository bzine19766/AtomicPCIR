theory Minor_PCIR
  imports Minor_Reductions
begin

text \<open>
  Statements of "Configuration Quotients for Graph Coloring" about the original PCIR system:
  Corollary 6.2 (the pruned search of Algorithm 2 of the PCIR paper), Proposition three
  (keeping the Add steps but forgetting R), and Proposition kn (complete graphs).
\<close>

context fixed_graph
begin

section \<open>Corollary 6.2: the pruned search of PCIR\<close>

text \<open>Algorithm 2 of the PCIR paper explores the tree of PCIR and discards a configuration
  exactly when its number of committed classes exceeds the incumbent beta.  The configurations
  it can reach with a given beta are those reachable without passing a discarded one.\<close>

definition prune :: "nat \<Rightarrow> 'a config \<Rightarrow> 'a config \<Rightarrow> bool" where
  "prune \<beta> = (\<lambda>c c'. c \<rightarrow>G c' \<and> rsize c' \<le> \<beta>)\<^sup>*\<^sup>*"

lemma step_rsize: "c \<rightarrow>G c' \<Longrightarrow> rsize c \<le> rsize c'"
proof -
  assume st: "c \<rightarrow>G c'"
  obtain P R I C where c: "c = (P, R, I, C)" by (cases c) auto
  have "(P, R, I, C) \<rightarrow>G c'" using st c by simp
  then show ?thesis unfolding c step_unfold by auto
qed

lemma reach_rsize: "c \<rightarrow>G* t \<Longrightarrow> rsize c \<le> rsize t"
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step y z)
  then show ?case using step_rsize[OF step.hyps(2)] by simp
qed

lemma reach_prune:
  assumes "c \<rightarrow>G* t" and "rsize t \<le> \<beta>"
  shows "prune \<beta> c t"
  using assms
proof (induction rule: converse_rtranclp_induct)
  case base
  then show ?case unfolding prune_def by simp
next
  case (step c c')
  have "rsize c' \<le> rsize t" by (rule reach_rsize[OF step.hyps(2)])
  then have "c \<rightarrow>G c' \<and> rsize c' \<le> \<beta>" using step.hyps(1) step.prems by simp
  moreover have "prune \<beta> c' t" by (rule step.IH[OF step.prems])
  ultimately show ?case unfolding prune_def by (rule converse_rtranclp_into_rtranclp)
qed

lemma prune_reach: "prune \<beta> c t \<Longrightarrow> c \<rightarrow>G* t"
  unfolding prune_def
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by simp
next
  case (step y z)
  then show ?case by (simp add: rtranclp.rtrancl_into_rtrancl)
qed

theorem alg2_complete:
  assumes "chromatic_num V \<le> \<beta>"
  shows "\<exists>t. prune \<beta> \<Gamma>0 t \<and> is_terminal t \<and> rsize t = chromatic_num V"
proof -
  from corollary_8_1_Global_Completeness obtain t where
    r: "t \<in> ReachG" and c: "is_terminal t \<and> (case t of (_, R_f, _, _) \<Rightarrow> length R_f = chromatic_num V)"
    by blast
  have rs: "rsize t = chromatic_num V" using c by (cases t) simp
  have "\<Gamma>0 \<rightarrow>G* t" using r unfolding ReachG_def by simp
  then have "prune \<beta> \<Gamma>0 t" by (rule reach_prune) (simp add: rs assms)
  then show ?thesis using c rs by blast
qed

theorem alg2_sound:
  assumes "prune \<beta> \<Gamma>0 t" and "is_terminal t"
  shows "chromatic_num V \<le> rsize t"
proof -
  have "t \<in> ReachG" using prune_reach[OF assms(1)] unfolding ReachG_def by simp
  then show ?thesis by (rule universal_lower_bound[OF _ assms(2)])
qed

corollary alg2_exact:
  assumes "chromatic_num V \<le> \<beta>"
  shows "Min (rsize ` {t. prune \<beta> \<Gamma>0 t \<and> is_terminal t}) = chromatic_num V"
proof (rule Min_eqI)
  have "{t. prune \<beta> \<Gamma>0 t \<and> is_terminal t} \<subseteq> ReachG"
    using prune_reach unfolding ReachG_def by blast
  then show "finite (rsize ` {t. prune \<beta> \<Gamma>0 t \<and> is_terminal t})"
    using finite_ReachG by (meson finite_imageI finite_subset)
next
  fix y assume "y \<in> rsize ` {t. prune \<beta> \<Gamma>0 t \<and> is_terminal t}"
  then obtain t where "prune \<beta> \<Gamma>0 t" "is_terminal t" "y = rsize t" by blast
  then show "chromatic_num V \<le> y" using alg2_sound by simp
next
  obtain t where "prune \<beta> \<Gamma>0 t" "is_terminal t" "rsize t = chromatic_num V"
    using alg2_complete[OF assms] by blast
  then show "chromatic_num V \<in> rsize ` {t. prune \<beta> \<Gamma>0 t \<and> is_terminal t}" by force
qed

section \<open>Proposition three: keeping the Add steps\<close>

lemma card_nested_pairs: "card (Sigma (Pow V) Pow) = 3 ^ card V"
proof -
  have fPow: "finite (Pow V)" using finite_V by simp
  have "card (Sigma (Pow V) Pow) = (\<Sum>P\<in>Pow V. card (Pow P))"
    by (rule card_SigmaI[OF fPow]) (use finite_V in \<open>auto intro: finite_subset\<close>)
  also have "\<dots> = (\<Sum>P\<in>Pow V. (2::nat) ^ card P)"
  proof (rule sum.cong[OF refl])
    fix P assume "P \<in> Pow V"
    then have "finite P" using finite_V by (auto intro: finite_subset)
    then show "card (Pow P) = 2 ^ card P" by (rule card_Pow)
  qed
  also have "\<dots> = (1 + 2) ^ card V" by (rule sum_Pow_power_card[OF finite_V])
  also have "(1 + 2 :: nat) = 3" by simp
  finally show ?thesis .
qed

theorem add_states_bound: "card {(P, I). \<exists>R C. (P, R, I, C) \<in> ReachG} \<le> 3 ^ card V"
proof -
  have sub: "{(P, I). \<exists>R C. (P, R, I, C) \<in> ReachG} \<subseteq> Sigma (Pow V) Pow"
  proof
    fix x assume "x \<in> {(P, I). \<exists>R C. (P, R, I, C) \<in> ReachG}"
    then obtain P I R C where x: "x = (P, I)" and r: "(P, R, I, C) \<in> ReachG" by blast
    have wf: "well_formed (P, R, I, C)" by (rule reachable_well_formed[OF r])
    have h: "P \<subseteq> V \<and> I \<subseteq> P" using wf unfolding well_formed_def by (simp only: prod.case) blast
    then have "P \<subseteq> V" "I \<subseteq> P" by simp_all
    then show "x \<in> Sigma (Pow V) Pow" using x by simp
  qed
  have fin: "finite (Sigma (Pow V) Pow)"
    using finite_V by (intro finite_SigmaI) (auto intro: finite_subset)
  have "card {(P, I). \<exists>R C. (P, R, I, C) \<in> ReachG} \<le> card (Sigma (Pow V) Pow)"
    by (rule card_mono[OF fin sub])
  then show ?thesis by (simp only: card_nested_pairs)
qed

end

locale edgeless_graph = fixed_graph +
  assumes no_edges: "E = {}"
begin

theorem edgeless_MIS: "MIS_P V = {V}"
proof (rule set_eqI)
  fix M
  show "M \<in> MIS_P V \<longleftrightarrow> M \<in> {V}"
  proof
    assume "M \<in> MIS_P V"
    then have "M \<subseteq> V" and "\<forall>v \<in> V - M. \<exists>u \<in> M. (u, v) \<in> E"
      by (simp_all add: MIS_P_def is_maximal_indep_def)
    then show "M \<in> {V}" using no_edges by auto
  next
    assume "M \<in> {V}"
    then show "M \<in> MIS_P V"
      unfolding MIS_P_def is_maximal_indep_def is_indep_def using no_edges by auto
  qed
qed

theorem edgeless_root_states: "{I. \<exists>C. (V, [], I, C) \<in> ReachG} = Pow V"
proof (rule set_eqI)
  fix I
  show "I \<in> {I. \<exists>C. (V, [], I, C) \<in> ReachG} \<longleftrightarrow> I \<in> Pow V"
  proof
    assume "I \<in> {I. \<exists>C. (V, [], I, C) \<in> ReachG}"
    then obtain C where r: "(V, [], I, C) \<in> ReachG" by blast
    have "well_formed (V, [], I, C)" by (rule reachable_well_formed[OF r])
    then show "I \<in> Pow V" unfolding well_formed_def by simp
  next
    assume "I \<in> Pow V"
    then have IV: "I \<subseteq> V" by simp
    have p: "pool [] = V" unfolding pool_def by simp
    have "is_indep I" unfolding is_indep_def using IV no_edges by simp
    then have "(pool [], [], I, candidate_set (pool []) I) \<in> reach_form"
      unfolding reach_form_def using rmis.rmis_nil IV p by blast
    then have "(V, [], I, candidate_set V I) \<in> ReachG"
      using reach_form_subset_ReachG p by auto
    then show "I \<in> {I. \<exists>C. (V, [], I, C) \<in> ReachG}" by blast
  qed
qed

corollary edgeless_root_count: "card {I. \<exists>C. (V, [], I, C) \<in> ReachG} = 2 ^ card V"
  unfolding edgeless_root_states using finite_V by (rule card_Pow)

end

locale complete_graph = fixed_graph +
  assumes complete: "u \<in> V \<Longrightarrow> w \<in> V \<Longrightarrow> u \<noteq> w \<Longrightarrow> (u, w) \<in> E"
begin

section \<open>Proposition kn: complete graphs\<close>

lemma complete_MIS:
  assumes PV: "P \<subseteq> V" and ne: "P \<noteq> {}"
  shows "MIS_P P = (\<lambda>v. {v}) ` P"
proof (rule set_eqI)
  fix M
  show "M \<in> MIS_P P \<longleftrightarrow> M \<in> (\<lambda>v. {v}) ` P"
  proof
    assume M: "M \<in> MIS_P P"
    have MP: "M \<subseteq> P" and ind: "is_indep M" using M by (simp_all add: MIS_P_def is_maximal_indep_def)
    have "M \<noteq> {}" by (rule MIS_P_nonempty[OF ne M])
    then obtain v where vM: "v \<in> M" by blast
    have "u = v" if uM: "u \<in> M" for u
    proof (rule ccontr)
      assume "u \<noteq> v"
      moreover have "u \<in> V" "v \<in> V" using uM vM MP PV by auto
      ultimately have "(u, v) \<in> E" by (rule complete[rotated -1])
      then show False using ind uM vM \<open>u \<noteq> v\<close> unfolding is_indep_def by blast
    qed
    then have "M = {v}" using vM by blast
    then show "M \<in> (\<lambda>v. {v}) ` P" using vM MP by blast
  next
    assume "M \<in> (\<lambda>v. {v}) ` P"
    then obtain v where vP: "v \<in> P" and Mv: "M = {v}" by blast
    have vV: "v \<in> V" using vP PV by blast
    have mx: "\<forall>x \<in> P - {v}. \<exists>u \<in> {v}. (u, x) \<in> E"
    proof
      fix x assume "x \<in> P - {v}"
      then have "x \<in> V" "x \<noteq> v" using PV by auto
      then have "(v, x) \<in> E" using complete[OF vV] by auto
      then show "\<exists>u \<in> {v}. (u, x) \<in> E" by blast
    qed
    show "M \<in> MIS_P P"
      unfolding Mv MIS_P_def is_maximal_indep_def is_indep_def using vP vV mx by simp
  qed
qed

lemma pool_singletons: "pool (map (\<lambda>v. {v}) xs) = V - set xs"
  unfolding pool_def by simp

lemma complete_rmis: "rmis R \<longleftrightarrow> (\<exists>xs. distinct xs \<and> set xs \<subseteq> V \<and> R = map (\<lambda>v. {v}) xs)"
proof
  assume "rmis R"
  then show "\<exists>xs. distinct xs \<and> set xs \<subseteq> V \<and> R = map (\<lambda>v. {v}) xs"
  proof (induction rule: rmis.induct)
    case rmis_nil
    show ?case by (rule exI[of _ "[]"]) simp
  next
    case (rmis_snoc R M)
    obtain xs where d: "distinct xs" and s: "set xs \<subseteq> V" and R: "R = map (\<lambda>v. {v}) xs"
      using rmis_snoc.IH by blast
    have M: "M \<in> MIS_P (pool R)"
      using rmis_snoc.hyps(3) by (simp add: MIS_P_def is_maximal_indep_def)
    then obtain v where v: "v \<in> pool R" and Mv: "M = {v}"
      using complete_MIS[OF pool_subset_V rmis_snoc.hyps(2)] by blast
    have "v \<in> V" "v \<notin> set xs" using v unfolding R pool_singletons by simp_all
    then show ?case using d s R Mv by (intro exI[of _ "xs @ [v]"]) simp
  qed
next
  assume "\<exists>xs. distinct xs \<and> set xs \<subseteq> V \<and> R = map (\<lambda>v. {v}) xs"
  then obtain xs where d: "distinct xs" and s: "set xs \<subseteq> V" and R: "R = map (\<lambda>v. {v}) xs" by blast
  have "rmis (map (\<lambda>v. {v}) xs)" using d s
  proof (induction xs rule: rev_induct)
    case Nil
    then show ?case by (simp add: rmis.rmis_nil)
  next
    case (snoc x xs)
    have IH: "rmis (map (\<lambda>v. {v}) xs)" using snoc by simp
    have xP: "x \<in> pool (map (\<lambda>v. {v}) xs)" using snoc.prems unfolding pool_singletons by simp
    then have ne: "pool (map (\<lambda>v. {v}) xs) \<noteq> {}" by blast
    have "{x} \<in> MIS_P (pool (map (\<lambda>v. {v}) xs))"
      using complete_MIS[OF pool_subset_V ne] xP by blast
    then have "is_maximal_indep (pool (map (\<lambda>v. {v}) xs)) {x}" by (simp add: MIS_P_def)
    then have "rmis (map (\<lambda>v. {v}) xs @ [{x}])" by (rule rmis.rmis_snoc[OF IH ne])
    then show ?case by simp
  qed
  then show "rmis R" unfolding R .
qed

definition dlists :: "'a list set" where
  "dlists = {xs. distinct xs \<and> set xs \<subseteq> V}"

lemma rmis_sequences_dlists: "rmis_sequences = map (\<lambda>v. {v}) ` dlists"
  unfolding rmis_sequences_def dlists_def using complete_rmis by auto

lemma card_dlists: "card dlists = (\<Sum>k\<le>card V. \<Prod>{card V - k + 1 .. card V})"
proof -
  define D where "D k = {xs. length xs = k \<and> distinct xs \<and> set xs \<subseteq> V}" for k
  have eq: "dlists = (\<Union>k\<in>{..card V}. D k)"
  proof (rule set_eqI)
    fix xs
    show "xs \<in> dlists \<longleftrightarrow> xs \<in> (\<Union>k\<in>{..card V}. D k)"
    proof
      assume "xs \<in> dlists"
      then have d: "distinct xs" and s: "set xs \<subseteq> V" unfolding dlists_def by simp_all
      have "length xs = card (set xs)" using d by (simp add: distinct_card)
      also have "\<dots> \<le> card V" by (rule card_mono[OF finite_V s])
      finally show "xs \<in> (\<Union>k\<in>{..card V}. D k)" using d s unfolding D_def by auto
    next
      assume "xs \<in> (\<Union>k\<in>{..card V}. D k)"
      then show "xs \<in> dlists" unfolding D_def dlists_def by auto
    qed
  qed
  have fD: "finite (D k)" for k
  proof -
    have "D k \<subseteq> {xs. set xs \<subseteq> V \<and> length xs = k}" unfolding D_def by blast
    moreover have "finite {xs. set xs \<subseteq> V \<and> length xs = k}" by (rule finite_lists_length_eq[OF finite_V])
    ultimately show ?thesis by (rule finite_subset)
  qed
  have disj: "\<forall>i\<in>{..card V}. \<forall>j\<in>{..card V}. i \<noteq> j \<longrightarrow> D i \<inter> D j = {}"
    unfolding D_def by auto
  have "card dlists = (\<Sum>k\<le>card V. card (D k))"
    unfolding eq by (rule card_UN_disjoint[OF finite_atMost]) (use fD disj in auto)
  also have "\<dots> = (\<Sum>k\<le>card V. \<Prod>{card V - k + 1 .. card V})"
  proof (rule sum.cong[OF refl])
    fix k assume "k \<in> {..card V}"
    then have "k \<le> card V" by simp
    then show "card (D k) = \<Prod>{card V - k + 1 .. card V}"
      unfolding D_def by (rule card_lists_distinct_length_eq[OF finite_V])
  qed
  finally show ?thesis .
qed

theorem complete_ReachA: "card ReachA = (\<Sum>m\<le>card V. fact (card V) div fact m)"
proof -
  have inj: "inj_on (map (\<lambda>v. {v})) dlists"
    by (rule inj_onI) (simp add: inj_map_eq_map inj_on_def)
  have "card ReachA = card rmis_sequences" by (rule card_ReachA)
  also have "\<dots> = card dlists" unfolding rmis_sequences_dlists by (rule card_image[OF inj])
  also have "\<dots> = (\<Sum>k\<le>card V. \<Prod>{card V - k + 1 .. card V})" by (rule card_dlists)
  also have "\<dots> = (\<Sum>k\<le>card V. fact (card V) div fact (card V - k))"
  proof (rule sum.cong[OF refl])
    fix k assume "k \<in> {..card V}"
    then have "card V - k \<le> card V" by simp
    then have "fact (card V) div fact (card V - k) = \<Prod>{card V - k + 1 .. card V}"
      by (rule fact_div_fact)
    then show "\<Prod>{card V - k + 1 .. card V} = fact (card V) div fact (card V - k)" by simp
  qed
  also have "\<dots> = (\<Sum>m\<le>card V. fact (card V) div fact m)"
  proof -
    have "(\<Sum>m\<in>{0..card V}. fact (card V) div fact m :: nat)
          = (\<Sum>k\<in>{0..card V}. fact (card V) div fact (card V + 0 - k))"
      by (rule sum.atLeastAtMost_rev)
    then show ?thesis by (simp add: atLeast0AtMost)
  qed
  finally show ?thesis .
qed

corollary complete_ReachA_ge: "fact (card V) \<le> card ReachA"
proof -
  have "fact (card V) div fact 0 \<le> (\<Sum>m\<le>card V. fact (card V) div fact m :: nat)"
    by (rule member_le_sum) simp_all
  then show ?thesis unfolding complete_ReachA by simp
qed

theorem complete_ReachQ: "ReachQ = Pow V"
proof (rule set_eqI)
  fix P
  show "P \<in> ReachQ \<longleftrightarrow> P \<in> Pow V"
  proof
    assume "P \<in> ReachQ"
    then show "P \<in> Pow V" unfolding ReachQ_eq using pool_subset_V by auto
  next
    assume "P \<in> Pow V"
    then have PV: "P \<subseteq> V" by simp
    define xs where "xs = sorted_list_of_set (V - P)"
    have fin: "finite (V - P)" using finite_V by simp
    have d: "distinct xs" and s: "set xs = V - P" unfolding xs_def using fin by simp_all
    have r: "rmis (map (\<lambda>v. {v}) xs)" using complete_rmis d s by blast
    have "pool (map (\<lambda>v. {v}) xs) = P" unfolding pool_singletons s using PV by blast
    then show "P \<in> ReachQ" unfolding ReachQ_eq using r by blast
  qed
qed

corollary complete_card_ReachQ: "card ReachQ = 2 ^ card V"
  unfolding complete_ReachQ using finite_V by (rule card_Pow)

end

end
