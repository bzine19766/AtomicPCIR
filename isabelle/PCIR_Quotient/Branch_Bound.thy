theory Branch_Bound
  imports Exact_Reductions "HOL-Library.Multiset"
begin

text \<open>
  Section 6 of "Configuration Quotients for Graph Coloring": Algorithm 1 (branch and bound
  on Quotient PCIR) and Theorem 6.1 (exactness under any fair schedule).

  Model.  The algorithm is a transition system on global states.  Pending items form a
  multiset; every item that has been removed from pending and is being processed sits in
  the multiset @{term act} together with its stage.  Each line of the algorithm is a
  separate event of one item, and events of different items interleave arbitrarily, so
  any number of workers and any schedule are covered:
  \<^item> \<open>take\<close>: remove an item from pending (line 3);
  \<^item> \<open>final\<close>: an item with empty pool performs the atomic minimum on beta (line 4, A2);
  \<^item> \<open>snap\<close>: read beta once into a local snapshot b, possibly outdated later (line 5, A2);
  \<^item> \<open>bound_cut\<close>/\<open>bound_pass\<close>: the lower bound test of line 6;
  \<^item> \<open>table_cut\<close>/\<open>table_pass\<close>: the read of D[P] at line 7;
  \<^item> \<open>claim\<close>: the write of D[P] and the choice of the pivot or the size rule (lines 8-9);
    reading and writing D[P] are separate events, as Remark 6.2 allows;
  \<^item> \<open>expand\<close>: add one selected child to pending (line 10);
  \<^item> \<open>finish\<close>: the item has added all its children.
  No event discards a claimed item, which is (A3); items are never lost, which is (A1).
  The lower bound @{term lb} is any admissible bound; the clique number is one
  (@{thm fixed_graph.clique_le_chromatic}).
\<close>

datatype 'a stage = Taken | Snap nat | Checked nat | Read nat | Expanding "'a set set"

record 'a bst =
  pend :: "'a astate multiset"
  act  :: "('a astate \<times> 'a stage) multiset"
  beta :: nat
  tab  :: "'a set \<Rightarrow> nat option"

fun snap_of :: "'a stage \<Rightarrow> nat option" where
  "snap_of (Snap b) = Some b"
| "snap_of (Checked b) = Some b"
| "snap_of (Read b) = Some b"
| "snap_of _ = None"

fun pre_stage :: "'a stage \<Rightarrow> bool" where
  "pre_stage (Expanding _) = False"
| "pre_stage _ = True"

lemma mem_diff_other: "a \<in># M \<Longrightarrow> a \<noteq> b \<Longrightarrow> a \<in># M - {#b#}"
  by (simp add: in_diff_count)

lemma ball_replace: "\<forall>e\<in>#A. Q e \<Longrightarrow> Q e1 \<Longrightarrow> \<forall>e\<in>#add_mset e1 (A - {#e0#}). Q e"
  by (auto dest: in_diffD)

lemma ball_remove: "\<forall>e\<in>#A. Q e \<Longrightarrow> \<forall>e\<in>#A - {#e0#}. Q e"
  by (auto dest: in_diffD)

locale bnb = fixed_graph V E for V :: "'a::linorder set" and E :: "('a \<times> 'a) set" +
  fixes lb :: "'a set \<Rightarrow> nat"
  assumes lb_adm: "P \<subseteq> V \<Longrightarrow> lb P \<le> chromatic_num P"
begin

section \<open>Auxiliary facts\<close>

lemma rmis_chi_lb: "rmis R \<Longrightarrow> chromatic_num V \<le> length R + chromatic_num (pool R)"
proof (induction rule: rmis.induct)
  case rmis_nil
  then show ?case by (simp add: pool_nil)
next
  case (rmis_snoc R M)
  have M: "M \<in> MIS_P (pool R)"
    using rmis_snoc.hyps(3) unfolding MIS_P_def is_maximal_indep_def by blast
  have "chromatic_num (pool R) \<le> 1 + chromatic_num (pool R - M)"
    by (rule mis_recurrence_lower[OF pool_subset_V M])
  then show ?case using rmis_snoc.IH by (simp add: pool_snoc)
qed

lemma accepts_Q_length:
  assumes "accepts qstepP qfin P ls" "P \<subseteq> V"
  shows "length ls \<le> card P"
  using assms
proof (induction rule: accepts.induct)
  case (accepts_final P)
  then show ?case by simp
next
  case (accepts_step P a P' ls)
  from accepts_step.hyps(1) have ne: "P \<noteq> {}" and a: "a \<in> MIS_P P" and P': "P' = P - a"
    by (auto simp: qstepP_iff)
  have "astep (P, []) a (P - a, [] @ [a])" using ne a by (rule astep.intros)
  then have "card (P - a) < card P" using astep_pool_shrinks accepts_step.prems by blast
  moreover have "length ls \<le> card P'" using accepts_step.IH accepts_step.prems P' by blast
  ultimately show ?case using P' by simp
qed

lemma chromatic_le_card:
  assumes "P \<subseteq> V"
  shows "chromatic_num P \<le> card P"
proof -
  obtain ls where acc: "accepts qstepP qfin P ls" and len: "length ls = chromatic_num P"
    using accepts_Q_attained[OF assms] by blast
  have "length ls \<le> card P" by (rule accepts_Q_length[OF acc assms])
  then show ?thesis using len by simp
qed

section \<open>Algorithm 1 as a transition system\<close>

definition binit :: "'a bst" where
  "binit = \<lparr>pend = {#A0#}, act = {#}, beta = card V + 1, tab = (\<lambda>_. None)\<rparr>"

inductive bstep :: "'a bst \<Rightarrow> 'a bst \<Rightarrow> bool" where
  take: "x \<in># pend s \<Longrightarrow>
     bstep s (s\<lparr>pend := pend s - {#x#}, act := add_mset (x, Taken) (act s)\<rparr>)"
| final: "\<lbrakk> ((P, R), Taken) \<in># act s; P = {} \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := act s - {#((P, R), Taken)#}, beta := min (beta s) (length R)\<rparr>)"
| snap: "\<lbrakk> ((P, R), Taken) \<in># act s; P \<noteq> {} \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := add_mset ((P, R), Snap (beta s)) (act s - {#((P, R), Taken)#})\<rparr>)"
| bound_cut: "\<lbrakk> ((P, R), Snap b) \<in># act s; b \<le> length R + lb P \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := act s - {#((P, R), Snap b)#}\<rparr>)"
| bound_pass: "\<lbrakk> ((P, R), Snap b) \<in># act s; length R + lb P < b \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := add_mset ((P, R), Checked b) (act s - {#((P, R), Snap b)#})\<rparr>)"
| table_cut: "\<lbrakk> ((P, R), Checked b) \<in># act s; tab s P = Some e; e \<le> length R \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := act s - {#((P, R), Checked b)#}\<rparr>)"
| table_pass: "\<lbrakk> ((P, R), Checked b) \<in># act s; \<forall>e. tab s P = Some e \<longrightarrow> length R < e \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := add_mset ((P, R), Read b) (act s - {#((P, R), Checked b)#})\<rparr>)"
| claim: "\<lbrakk> ((P, R), Read b) \<in># act s; allowed P (b - 1 - length R) \<sigma> \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>act := add_mset ((P, R), Expanding \<sigma>) (act s - {#((P, R), Read b)#}),
                tab := (tab s)(P := Some (length R))\<rparr>)"
| expand: "\<lbrakk> ((P, R), Expanding \<sigma>) \<in># act s; M \<in> \<sigma> \<rbrakk> \<Longrightarrow>
     bstep s (s\<lparr>pend := add_mset (P - M, R @ [M]) (pend s),
                act := add_mset ((P, R), Expanding (\<sigma> - {M})) (act s - {#((P, R), Expanding \<sigma>)#})\<rparr>)"
| finish: "((P, R), Expanding {}) \<in># act s \<Longrightarrow>
     bstep s (s\<lparr>act := act s - {#((P, R), Expanding {})#}\<rparr>)"

definition BReach :: "'a bst set" where
  "BReach = {s. bstep\<^sup>*\<^sup>* binit s}"

definition quiescent :: "'a bst \<Rightarrow> bool" where
  "quiescent s \<longleftrightarrow> pend s = {#} \<and> act s = {#}"

lemma BReach_init: "binit \<in> BReach"
  unfolding BReach_def by simp

lemma BReach_step: "s \<in> BReach \<Longrightarrow> bstep s s' \<Longrightarrow> s' \<in> BReach"
  unfolding BReach_def by (auto intro: rtranclp.rtrancl_into_rtrancl)

lemma beta_dec: "bstep s s' \<Longrightarrow> beta s' \<le> beta s"
  by (induction rule: bstep.induct) auto

section \<open>Invariant A: well-formed items, snapshots, table and incumbent\<close>

definition item_ok :: "'a astate \<Rightarrow> bool" where
  "item_ok x \<longleftrightarrow> rmis (snd x) \<and> fst x = pool (snd x)"

definition ent_ok :: "nat \<Rightarrow> 'a astate \<times> 'a stage \<Rightarrow> bool" where
  "ent_ok bt e \<longleftrightarrow> item_ok (fst e) \<and> (snd e \<noteq> Taken \<longrightarrow> fst (fst e) \<noteq> {}) \<and>
     (\<forall>b. snap_of (snd e) = Some b \<longrightarrow> bt \<le> b) \<and>
     (\<forall>\<sigma>. snd e = Expanding \<sigma> \<longrightarrow> \<sigma> \<subseteq> MIS_P (fst (fst e)))"

definition invA :: "'a bst \<Rightarrow> bool" where
  "invA s \<longleftrightarrow> (\<forall>x\<in>#pend s. item_ok x) \<and> (\<forall>e\<in>#act s. ent_ok (beta s) e) \<and>
     (\<forall>P e. tab s P = Some e \<longrightarrow> chromatic_num V \<le> e + chromatic_num P) \<and>
     chromatic_num V \<le> beta s"

lemma ent_ok_mono: "bt' \<le> bt \<Longrightarrow> ent_ok bt e \<Longrightarrow> ent_ok bt' e"
  unfolding ent_ok_def by auto

lemma item_ok_V: "item_ok x \<Longrightarrow> fst x \<subseteq> V"
  unfolding item_ok_def using pool_subset_V by simp

lemma item_ok_chi: "item_ok x \<Longrightarrow> chromatic_num V \<le> length (snd x) + chromatic_num (fst x)"
  unfolding item_ok_def using rmis_chi_lb by simp

lemma invA_init: "invA binit"
proof -
  have "item_ok A0" unfolding item_ok_def A0_def by (simp add: rmis_nil pool_nil)
  moreover have "chromatic_num V \<le> card V + 1" using chromatic_le_card[of V] by simp
  ultimately show ?thesis unfolding invA_def binit_def by simp
qed

lemma invA_step:
  assumes st: "bstep s s'" and inv: "invA s"
  shows "invA s'"
proof -
  have pendA: "\<forall>x\<in>#pend s. item_ok x" and actA: "\<forall>e\<in>#act s. ent_ok (beta s) e"
    and tabA: "\<forall>P e. tab s P = Some e \<longrightarrow> chromatic_num V \<le> e + chromatic_num P"
    and betaA: "chromatic_num V \<le> beta s"
    using inv unfolding invA_def by auto
  from st show ?thesis
  proof (cases rule: bstep.cases)
    case (take x)
    have "item_ok x" using pendA take(2) by blast
    then have "ent_ok (beta s) (x, Taken)" unfolding ent_ok_def by simp
    then show ?thesis using pendA actA tabA betaA unfolding invA_def take(1)
      by (auto dest: in_diffD)
  next
    case (final P R)
    have e: "ent_ok (beta s) ((P, R), Taken)" using actA final(2) by blast
    then have "chromatic_num V \<le> length R + chromatic_num P"
      using item_ok_chi unfolding ent_ok_def by fastforce
    then have "chromatic_num V \<le> length R" using final(3) chromatic_num_empty by simp
    then have b: "chromatic_num V \<le> min (beta s) (length R)" using betaA by simp
    have "\<forall>e\<in>#act s - {#((P, R), Taken)#}. ent_ok (min (beta s) (length R)) e"
      using actA ent_ok_mono[of "min (beta s) (length R)" "beta s"] by (auto dest: in_diffD)
    then show ?thesis using pendA tabA b unfolding invA_def final(1) by simp
  next
    case (snap P R)
    have e: "ent_ok (beta s) ((P, R), Taken)" using actA snap(2) by blast
    then have "ent_ok (beta s) ((P, R), Snap (beta s))" using snap(3) unfolding ent_ok_def by simp
    then have "\<forall>e\<in>#act s'. ent_ok (beta s') e"
      using ball_replace[OF actA] snap(1) by simp
    then show ?thesis using pendA tabA betaA snap(1) unfolding invA_def by simp
  next
    case (bound_cut P R b)
    then show ?thesis using pendA actA tabA betaA ball_remove unfolding invA_def by simp
  next
    case (bound_pass P R b)
    have e: "ent_ok (beta s) ((P, R), Snap b)" using actA bound_pass(2) by blast
    then have "ent_ok (beta s) ((P, R), Checked b)" unfolding ent_ok_def by simp
    then have "\<forall>e\<in>#act s'. ent_ok (beta s') e"
      using ball_replace[OF actA] bound_pass(1) by simp
    then show ?thesis using pendA tabA betaA bound_pass(1) unfolding invA_def by simp
  next
    case (table_cut P R b e)
    then show ?thesis using pendA actA tabA betaA ball_remove unfolding invA_def by simp
  next
    case (table_pass P R b)
    have e: "ent_ok (beta s) ((P, R), Checked b)" using actA table_pass(2) by blast
    then have "ent_ok (beta s) ((P, R), Read b)" unfolding ent_ok_def by simp
    then have "\<forall>e\<in>#act s'. ent_ok (beta s') e"
      using ball_replace[OF actA] table_pass(1) by simp
    then show ?thesis using pendA tabA betaA table_pass(1) unfolding invA_def by simp
  next
    case (claim P R b \<sigma>)
    have e: "ent_ok (beta s) ((P, R), Read b)" using actA claim(2) by blast
    then have ok: "item_ok (P, R)" and ne: "P \<noteq> {}" unfolding ent_ok_def by auto
    have "ent_ok (beta s) ((P, R), Expanding \<sigma>)"
      using ok ne allowed_sub[OF claim(3)] unfolding ent_ok_def by simp
    moreover have "chromatic_num V \<le> length R + chromatic_num P"
      using item_ok_chi[OF ok] by simp
    ultimately show ?thesis
      using pendA tabA betaA ball_replace[OF actA, of "((P, R), Expanding \<sigma>)"] claim(1)
      unfolding invA_def by simp
  next
    case (expand P R \<sigma> M)
    have e: "ent_ok (beta s) ((P, R), Expanding \<sigma>)" using actA expand(2) by blast
    then have ok: "item_ok (P, R)" and ne: "P \<noteq> {}" and sub: "\<sigma> \<subseteq> MIS_P P"
      unfolding ent_ok_def by auto
    have r: "rmis R" and Pp: "P = pool R" using ok unfolding item_ok_def by auto
    have M: "M \<in> MIS_P P" using sub expand(3) by blast
    have "rmis (R @ [M])"
      using r ne M Pp by (auto intro: rmis_snoc simp: MIS_P_def)
    then have child: "item_ok (P - M, R @ [M])" unfolding item_ok_def using Pp by (simp add: pool_snoc)
    have "ent_ok (beta s) ((P, R), Expanding (\<sigma> - {M}))"
      using ok ne sub unfolding ent_ok_def by auto
    then show ?thesis
      using pendA tabA betaA ball_replace[OF actA, of "((P, R), Expanding (\<sigma> - {M}))"] child expand(1)
      unfolding invA_def by simp
  next
    case (finish P R)
    then show ?thesis using pendA actA tabA betaA ball_remove unfolding invA_def by simp
  qed
qed

section \<open>Invariants B and C: a live critical item survives\<close>

text \<open>An item (P, R) is critical if its colors plus the chromatic number of its pool equal
  the chromatic number of G.  A critical item is a token if it has not yet claimed its pool
  (pending or in a stage before the write of D[P]) or if it is expanding with a selection
  that still contains an optimal step.\<close>

definition crit :: "'a astate \<Rightarrow> bool" where
  "crit x \<longleftrightarrow> length (snd x) + chromatic_num (fst x) = chromatic_num V"

definition pre_tok :: "'a bst \<Rightarrow> 'a astate \<Rightarrow> bool" where
  "pre_tok s x \<longleftrightarrow> crit x \<and> (x \<in># pend s \<or> (\<exists>st. (x, st) \<in># act s \<and> pre_stage st))"

definition exp_tok :: "'a bst \<Rightarrow> 'a astate \<Rightarrow> bool" where
  "exp_tok s x \<longleftrightarrow> crit x \<and> (\<exists>\<sigma>. (x, Expanding \<sigma>) \<in># act s \<and> exact_at (fst x) \<sigma>)"

definition tok :: "'a bst \<Rightarrow> 'a astate \<Rightarrow> bool" where
  "tok s x \<longleftrightarrow> pre_tok s x \<or> exp_tok s x"

text \<open>A pool is secured if beta is already optimal, or a token lives at a strictly smaller
  pool, or an expanding token lives at the pool itself.  This is the content of Lemma 6.1
  (discarded pools are covered) turned into an invariant.\<close>

definition secured :: "'a bst \<Rightarrow> 'a set \<Rightarrow> bool" where
  "secured s P \<longleftrightarrow> beta s \<le> chromatic_num V \<or> (\<exists>x. tok s x \<and> fst x \<subset> P) \<or>
     (\<exists>x. exp_tok s x \<and> fst x = P)"

definition invB :: "'a bst \<Rightarrow> bool" where
  "invB s \<longleftrightarrow> beta s \<le> chromatic_num V \<or> (\<exists>x. tok s x)"

definition invC :: "'a bst \<Rightarrow> bool" where
  "invC s \<longleftrightarrow> (\<forall>P e. tab s P = Some e \<longrightarrow> e + chromatic_num P = chromatic_num V \<longrightarrow> secured s P)"

lemma low_beta: "beta s \<le> chromatic_num V \<Longrightarrow> invB s \<and> invC s"
  unfolding invB_def invC_def secured_def by simp

lemma invBC_init: "invB binit \<and> invC binit"
proof -
  have "crit A0" unfolding crit_def A0_def by simp
  then have "pre_tok binit A0" unfolding pre_tok_def binit_def by simp
  then have "tok binit A0" unfolding tok_def by simp
  then have "invB binit" unfolding invB_def by blast
  moreover have "invC binit" unfolding invC_def binit_def by simp
  ultimately show ?thesis by simp
qed

lemma tok_mono:
  assumes "\<And>x. pre_tok s x \<Longrightarrow> pre_tok s' x" "\<And>x. exp_tok s x \<Longrightarrow> exp_tok s' x"
    "beta s' \<le> beta s" "tab s' = tab s" "invB s" "invC s"
  shows "invB s' \<and> invC s'"
proof -
  have tk: "tok s x \<Longrightarrow> tok s' x" for x using assms(1,2) unfolding tok_def by blast
  have sec: "secured s P \<Longrightarrow> secured s' P" for P
  proof -
    assume "secured s P"
    then consider "beta s \<le> chromatic_num V" | x where "tok s x" "fst x \<subset> P"
      | x where "exp_tok s x" "fst x = P"
      unfolding secured_def by blast
    then show "secured s' P"
    proof cases
      case 1
      then have "beta s' \<le> chromatic_num V" using assms(3) by simp
      then show ?thesis unfolding secured_def by simp
    next
      case (2 x)
      then show ?thesis using tk unfolding secured_def by blast
    next
      case (3 x)
      then show ?thesis using assms(2) unfolding secured_def by blast
    qed
  qed
  have "invB s'"
  proof (cases "beta s \<le> chromatic_num V")
    case True
    then show ?thesis using assms(3) unfolding invB_def by simp
  next
    case False
    then show ?thesis using assms(5) tk unfolding invB_def by blast
  qed
  moreover have "invC s'" using assms(4,6) sec unfolding invC_def by simp
  ultimately show ?thesis by simp
qed

lemma not_exact_empty: "\<not> exact_at P {}"
  unfolding exact_at_def by simp

lemma pre_tok_replace:
  assumes p: "\<And>z. z \<in># pend s \<Longrightarrow> z \<in># pend s'"
    and a: "act s' = add_mset (x0, st1) (act s - {#(x0, st0)#})"
    and o: "pre_stage st1 \<or> y \<noteq> x0 \<or> \<not> pre_stage st0" and t: "pre_tok s y"
  shows "pre_tok s' y"
proof -
  from t have c: "crit y" and m: "y \<in># pend s \<or> (\<exists>st. (y, st) \<in># act s \<and> pre_stage st)"
    unfolding pre_tok_def by auto
  from m show ?thesis
  proof
    assume "y \<in># pend s"
    then show ?thesis using c p unfolding pre_tok_def by blast
  next
    assume "\<exists>st. (y, st) \<in># act s \<and> pre_stage st"
    then obtain st where m1: "(y, st) \<in># act s" and ps: "pre_stage st" by blast
    show ?thesis
    proof (cases "(y, st) = (x0, st0)")
      case True
      then have "pre_stage st1" using o ps by auto
      moreover have "(y, st1) \<in># act s'" using a True by simp
      ultimately show ?thesis using c unfolding pre_tok_def by blast
    next
      case False
      then have "(y, st) \<in># act s - {#(x0, st0)#}" using m1 by (simp add: mem_diff_other)
      then have "(y, st) \<in># act s'" using a by simp
      then show ?thesis using c ps unfolding pre_tok_def by blast
    qed
  qed
qed

lemma pre_tok_remove:
  assumes p: "pend s' = pend s" and a: "act s' = act s - {#(x0, st0)#}"
    and o: "y \<noteq> x0 \<or> \<not> pre_stage st0" and t: "pre_tok s y"
  shows "pre_tok s' y"
proof -
  from t have c: "crit y" and m: "y \<in># pend s \<or> (\<exists>st. (y, st) \<in># act s \<and> pre_stage st)"
    unfolding pre_tok_def by auto
  from m show ?thesis
  proof
    assume "y \<in># pend s"
    then show ?thesis using c p unfolding pre_tok_def by simp
  next
    assume "\<exists>st. (y, st) \<in># act s \<and> pre_stage st"
    then obtain st where m1: "(y, st) \<in># act s" and ps: "pre_stage st" by blast
    have "(y, st) \<noteq> (x0, st0)" using o ps by auto
    then have "(y, st) \<in># act s - {#(x0, st0)#}" using m1 by (simp add: mem_diff_other)
    then show ?thesis using a c ps unfolding pre_tok_def by auto
  qed
qed

lemma exp_tok_keep:
  assumes a: "\<And>z. z \<in># act s - {#(x0, st0)#} \<Longrightarrow> z \<in># act s'"
    and o: "pre_stage st0 \<or> st0 = Expanding {}" and t: "exp_tok s y"
  shows "exp_tok s' y"
proof -
  from t obtain \<tau> where c: "crit y" and m: "(y, Expanding \<tau>) \<in># act s" and ex: "exact_at (fst y) \<tau>"
    unfolding exp_tok_def by blast
  have "(y, Expanding \<tau>) \<noteq> (x0, st0)" using o ex not_exact_empty by auto
  then have "(y, Expanding \<tau>) \<in># act s - {#(x0, st0)#}" using m by (simp add: mem_diff_other)
  then have "(y, Expanding \<tau>) \<in># act s'" by (rule a)
  then show ?thesis using c ex unfolding exp_tok_def by blast
qed

lemma bnb_BC_step:
  assumes st: "bstep s s'" and iA: "invA s" and iB: "invB s" and iC: "invC s"
  shows "invB s' \<and> invC s'"
proof (cases "beta s' \<le> chromatic_num V")
  case True
  then show ?thesis by (rule low_beta)
next
  case False
  then have hi': "chromatic_num V < beta s'" by simp
  then have hi: "chromatic_num V < beta s" using beta_dec[OF st] by simp
  have actA: "\<forall>e\<in>#act s. ent_ok (beta s) e"
    and tabA: "\<forall>P e. tab s P = Some e \<longrightarrow> chromatic_num V \<le> e + chromatic_num P"
    using iA unfolding invA_def by auto
  from st show ?thesis
  proof (cases rule: bstep.cases)
    case (take x)
    have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
    proof -
      assume "pre_tok s y"
      then have c: "crit y" and m: "y \<in># pend s \<or> (\<exists>st. (y, st) \<in># act s \<and> pre_stage st)"
        unfolding pre_tok_def by auto
      from m show "pre_tok s' y"
      proof
        assume y: "y \<in># pend s"
        show ?thesis
        proof (cases "y = x")
          case True
          then show ?thesis using c unfolding pre_tok_def take(1) by (auto intro: exI[of _ Taken])
        next
          case False
          have "y \<in># pend s - {#x#}" using y False by (rule mem_diff_other)
          then show ?thesis using c unfolding pre_tok_def take(1) by simp
        qed
      next
        assume "\<exists>st. (y, st) \<in># act s \<and> pre_stage st"
        then show ?thesis using c unfolding pre_tok_def take(1) by auto
      qed
    qed
    moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      unfolding exp_tok_def take(1) by auto
    moreover have "beta s' \<le> beta s" "tab s' = tab s" using take(1) by simp_all
    ultimately show ?thesis using iB iC by (rule tok_mono)
  next
    case (final P R)
    show ?thesis
    proof (cases "crit (P, R)")
      case True
      then have "length R = chromatic_num V" using final(3) chromatic_num_empty unfolding crit_def by simp
      then have "beta s' \<le> chromatic_num V" using final(1) by simp
      then show ?thesis using hi' by simp
    next
      case False
      have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
      proof -
        assume t: "pre_tok s y"
        then have "y \<noteq> (P, R)" using False unfolding pre_tok_def by blast
        then show ?thesis using t final(1) by (intro pre_tok_remove[of s' s "(P, R)" Taken]) simp_all
      qed
      moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
        using final(1) by (intro exp_tok_keep[of s "(P, R)" Taken s']) simp_all
      moreover have "beta s' \<le> beta s" "tab s' = tab s" using final(1) by simp_all
      ultimately show ?thesis using iB iC by (rule tok_mono)
    qed
  next
    case (snap P R)
    have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
      using snap(1) by (intro pre_tok_replace[of s s' "(P, R)" "Snap (beta s)" "Taken"]) simp_all
    moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using snap(1) by (intro exp_tok_keep[of s "(P, R)" "Taken" s']) simp_all
    moreover have "beta s' \<le> beta s" "tab s' = tab s" using snap(1) by simp_all
    ultimately show ?thesis using iB iC by (rule tok_mono)
  next
    case (bound_cut P R b)
    have e: "ent_ok (beta s) ((P, R), Snap b)" using actA bound_cut(2) by blast
    then have ok: "item_ok (P, R)" and bb: "beta s \<le> b" unfolding ent_ok_def by auto
    have "lb P \<le> chromatic_num P" using lb_adm item_ok_V[OF ok] by simp
    then have nc: "\<not> crit (P, R)" using bound_cut(3) bb hi unfolding crit_def by simp
    have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
    proof -
      assume t: "pre_tok s y"
      then have "y \<noteq> (P, R)" using nc unfolding pre_tok_def by blast
      then show ?thesis using t bound_cut(1) by (intro pre_tok_remove[of s' s "(P, R)" "Snap b"]) simp_all
    qed
    moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using bound_cut(1) by (intro exp_tok_keep[of s "(P, R)" "Snap b" s']) simp_all
    moreover have "beta s' \<le> beta s" "tab s' = tab s" using bound_cut(1) by simp_all
    ultimately show ?thesis using iB iC by (rule tok_mono)
  next
    case (bound_pass P R b)
    have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
      using bound_pass(1) by (intro pre_tok_replace[of s s' "(P, R)" "Checked b" "Snap b"]) simp_all
    moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using bound_pass(1) by (intro exp_tok_keep[of s "(P, R)" "Snap b" s']) simp_all
    moreover have "beta s' \<le> beta s" "tab s' = tab s" using bound_pass(1) by simp_all
    ultimately show ?thesis using iB iC by (rule tok_mono)
  next
    case (table_cut P R b e)
    \<comment> \<open>Tokens other than the discarded item survive.\<close>
    have keep_pre: "pre_tok s y \<Longrightarrow> y \<noteq> (P, R) \<Longrightarrow> pre_tok s' y" for y
      using table_cut(1) by (intro pre_tok_remove[of s' s "(P, R)" "Checked b"]) simp_all
    have keep_exp: "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using table_cut(1) by (intro exp_tok_keep[of s "(P, R)" "Checked b" s']) simp_all
    have keep_tok: "tok s y \<Longrightarrow> fst y \<noteq> P \<Longrightarrow> tok s' y" for y
      using keep_pre keep_exp unfolding tok_def by fastforce
    have beta_eq: "beta s' = beta s" "tab s' = tab s" using table_cut(1) by simp_all
    show ?thesis
    proof (cases "crit (P, R)")
      case False
      have pre: "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
        using keep_pre False unfolding pre_tok_def by blast
      have bl: "beta s' \<le> beta s" using beta_eq by simp
      show ?thesis using pre keep_exp bl beta_eq(2) iB iC by (rule tok_mono)
    next
      case True
      \<comment> \<open>Lemma 6.1: the entry was claimed by a critical item with the same number of colors.\<close>
      have "chromatic_num V \<le> e + chromatic_num P" using tabA table_cut(3) by blast
      then have "e + chromatic_num P = chromatic_num V"
        using True table_cut(4) unfolding crit_def by simp
      then have secP: "secured s P" using iC table_cut(3) unfolding invC_def by blast
      \<comment> \<open>A witness for P that is still alive after the discard.\<close>
      have wit: "(\<exists>x. tok s' x \<and> fst x \<subset> P) \<or> (\<exists>x. exp_tok s' x \<and> fst x = P)"
        using secP hi keep_tok keep_exp unfolding secured_def by force
      have B: "invB s'" using wit unfolding invB_def tok_def by blast
      have C: "secured s' Q" if "secured s Q" for Q
      proof -
        from that hi consider (a) x where "tok s x" "fst x \<subset> Q" | (b) x where "exp_tok s x" "fst x = Q"
          unfolding secured_def by force
        then show ?thesis
        proof cases
          case (a x)
          show ?thesis
          proof (cases "fst x = P")
            case False
            then show ?thesis using a keep_tok unfolding secured_def by blast
          next
            case True
            from wit show ?thesis
            proof
              assume "\<exists>z. tok s' z \<and> fst z \<subset> P"
              then show ?thesis using a True unfolding secured_def by force
            next
              assume "\<exists>z. exp_tok s' z \<and> fst z = P"
              then show ?thesis using a True unfolding secured_def tok_def by force
            qed
          qed
        next
          case (b x)
          then show ?thesis using keep_exp unfolding secured_def by blast
        qed
      qed
      have "invC s'" using iC C beta_eq unfolding invC_def by simp
      then show ?thesis using B by simp
    qed
  next
    case (table_pass P R b)
    have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
      using table_pass(1) by (intro pre_tok_replace[of s s' "(P, R)" "Read b" "Checked b"]) simp_all
    moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using table_pass(1) by (intro exp_tok_keep[of s "(P, R)" "Checked b" s']) simp_all
    moreover have "beta s' \<le> beta s" "tab s' = tab s" using table_pass(1) by simp_all
    ultimately show ?thesis using iB iC by (rule tok_mono)
  next
    case (claim P R b \<sigma>)
    have e: "ent_ok (beta s) ((P, R), Read b)" using actA claim(2) by blast
    then have ok: "item_ok (P, R)" and ne: "P \<noteq> {}" and bb: "beta s \<le> b"
      unfolding ent_ok_def by auto
    \<comment> \<open>A critical item claims with an exact selection: r = b - 1 - d is at least chi(G[P]).\<close>
    have cexp: "exp_tok s' (P, R)" if c: "crit (P, R)"
    proof -
      have "chromatic_num P \<le> b - 1 - length R" using c bb hi unfolding crit_def by simp
      then have "exact_at P \<sigma>" using allowed_exact[OF item_ok_V[OF ok, simplified] ne _ claim(3)]
        by simp
      moreover have "((P, R), Expanding \<sigma>) \<in># act s'" using claim(1) by simp
      ultimately show ?thesis using c unfolding exp_tok_def by auto
    qed
    have keep_pre: "pre_tok s y \<Longrightarrow> y \<noteq> (P, R) \<Longrightarrow> pre_tok s' y" for y
      using claim(1) by (intro pre_tok_replace[of s s' "(P, R)" "Expanding \<sigma>" "Read b"]) simp_all
    have keep_exp: "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using claim(1) by (intro exp_tok_keep[of s "(P, R)" "Read b" s']) simp_all
    have keep_tok: "tok s y \<Longrightarrow> tok s' y" for y
      using keep_pre keep_exp cexp unfolding tok_def pre_tok_def by fastforce
    have sec: "secured s Q \<Longrightarrow> secured s' Q" for Q
    proof -
      assume "secured s Q"
      with hi consider x where "tok s x" "fst x \<subset> Q" | x where "exp_tok s x" "fst x = Q"
        unfolding secured_def by force
      then show "secured s' Q"
      proof cases
        case (1 x)
        then show ?thesis using keep_tok unfolding secured_def by blast
      next
        case (2 x)
        then show ?thesis using keep_exp unfolding secured_def by blast
      qed
    qed
    have B: "invB s'"
    proof -
      from iB hi obtain x where "tok s x" unfolding invB_def by auto
      then have "tok s' x" by (rule keep_tok)
      then show ?thesis unfolding invB_def by blast
    qed
    have "invC s'"
      unfolding invC_def
    proof (intro allI impI)
      fix Q e assume t: "tab s' Q = Some e" and eq: "e + chromatic_num Q = chromatic_num V"
      show "secured s' Q"
      proof (cases "Q = P")
        case True
        then have "e = length R" using t claim(1) by simp
        then have "crit (P, R)" using eq True unfolding crit_def by simp
        then show ?thesis using cexp True unfolding secured_def by auto
      next
        case False
        then have "tab s Q = Some e" using t claim(1) by simp
        then show ?thesis using iC eq sec unfolding invC_def by blast
      qed
    qed
    then show ?thesis using B by simp
  next
    case (expand P R \<sigma> M)
    have e: "ent_ok (beta s) ((P, R), Expanding \<sigma>)" using actA expand(2) by blast
    then have ok: "item_ok (P, R)" and ne: "P \<noteq> {}" and sub: "\<sigma> \<subseteq> MIS_P P"
      unfolding ent_ok_def by auto
    have M: "M \<in> MIS_P P" using sub expand(3) by blast
    have Mne: "M \<noteq> {}" by (rule MIS_P_nonempty[OF ne M])
    have smaller: "P - M \<subset> P" using Mne MIS_P_subset[OF M] by blast
    have keep_pre: "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
      using expand(1) by (intro pre_tok_replace[of s s' "(P, R)" "Expanding (\<sigma> - {M})" "Expanding \<sigma>"]) simp_all
    \<comment> \<open>An expanding token either keeps an optimal step or has just emitted it.\<close>
    have keep_exp: "exp_tok s y \<Longrightarrow> exp_tok s' y \<or> (tok s' (P - M, R @ [M]) \<and> P - M \<subset> fst y)" for y
    proof -
      assume "exp_tok s y"
      then obtain \<tau> where c: "crit y" and m: "(y, Expanding \<tau>) \<in># act s" and ex: "exact_at (fst y) \<tau>"
        unfolding exp_tok_def by blast
      show ?thesis
      proof (cases "(y, Expanding \<tau>) = ((P, R), Expanding \<sigma>)")
        case False
        then have "(y, Expanding \<tau>) \<in># act s - {#((P, R), Expanding \<sigma>)#}" using m by (simp add: mem_diff_other)
        then have "(y, Expanding \<tau>) \<in># act s'" using expand(1) by simp
        then show ?thesis using c ex unfolding exp_tok_def by blast
      next
        case True
        then have y: "y = (P, R)" and t: "\<tau> = \<sigma>" by auto
        show ?thesis
        proof (cases "exact_at P (\<sigma> - {M})")
          case True
          then show ?thesis using c y expand(1) unfolding exp_tok_def by auto
        next
          case False
          then have "chromatic_num (P - M) + 1 = chromatic_num P"
            using ex y t unfolding exact_at_def by auto
          then have "crit (P - M, R @ [M])" using c y unfolding crit_def by simp
          then have "pre_tok s' (P - M, R @ [M])" unfolding pre_tok_def expand(1) by simp
          then show ?thesis using smaller y unfolding tok_def by simp
        qed
      qed
    qed
    have beta_eq: "beta s' = beta s" "tab s' = tab s" using expand(1) by simp_all
    have sec: "secured s Q \<Longrightarrow> secured s' Q" for Q
    proof -
      assume "secured s Q"
      with hi consider (a) x where "tok s x" "fst x \<subset> Q" | (b) x where "exp_tok s x" "fst x = Q"
        unfolding secured_def by force
      then show "secured s' Q"
      proof cases
        case (a x)
        from a(1) have "tok s' x \<or> (tok s' (P - M, R @ [M]) \<and> P - M \<subset> fst x)"
          using keep_pre keep_exp unfolding tok_def by blast
        then show ?thesis
        proof
          assume "tok s' x"
          then show ?thesis using a(2) unfolding secured_def by blast
        next
          assume ch: "tok s' (P - M, R @ [M]) \<and> P - M \<subset> fst x"
          then have "P - M \<subset> fst x" by simp
          then have "P - M \<subset> Q" using a(2) by (rule psubset_trans)
          then show ?thesis using ch unfolding secured_def by force
        qed
      next
        case (b x)
        from b(1) have "exp_tok s' x \<or> (tok s' (P - M, R @ [M]) \<and> P - M \<subset> fst x)"
          by (rule keep_exp)
        then show ?thesis
        proof
          assume "exp_tok s' x"
          then show ?thesis using b(2) unfolding secured_def by blast
        next
          assume ch: "tok s' (P - M, R @ [M]) \<and> P - M \<subset> fst x"
          then show ?thesis using b(2) unfolding secured_def by force
        qed
      qed
    qed
    have B: "invB s'"
    proof -
      from iB hi obtain x where "tok s x" unfolding invB_def by auto
      then have "tok s' x \<or> tok s' (P - M, R @ [M])"
        using keep_pre keep_exp unfolding tok_def by blast
      then show ?thesis unfolding invB_def by blast
    qed
    have "invC s'" using iC sec beta_eq unfolding invC_def by simp
    then show ?thesis using B by simp
  next
    case (finish P R)
    have "pre_tok s y \<Longrightarrow> pre_tok s' y" for y
      using finish(1) by (intro pre_tok_remove[of s' s "(P, R)" "Expanding {}"]) simp_all
    moreover have "exp_tok s y \<Longrightarrow> exp_tok s' y" for y
      using finish(1) by (intro exp_tok_keep[of s "(P, R)" "Expanding {}" s']) simp_all
    moreover have "beta s' \<le> beta s" "tab s' = tab s" using finish(1) by simp_all
    ultimately show ?thesis using iB iC by (rule tok_mono)
  qed
qed

definition inv :: "'a bst \<Rightarrow> bool" where
  "inv s \<longleftrightarrow> invA s \<and> invB s \<and> invC s"

lemma inv_reach:
  assumes "s \<in> BReach"
  shows "inv s"
proof -
  have "bstep\<^sup>*\<^sup>* binit s" using assms unfolding BReach_def by simp
  then show ?thesis
  proof (induction rule: rtranclp_induct)
    case base
    then show ?case using invA_init invBC_init unfolding inv_def by simp
  next
    case (step y z)
    then show ?case using invA_step bnb_BC_step unfolding inv_def by blast
  qed
qed

section \<open>Theorem 6.1, part 1: the returned value is the chromatic number\<close>

theorem bnb_exact:
  assumes "s \<in> BReach" "quiescent s"
  shows "beta s = chromatic_num V"
proof -
  have i: "inv s" by (rule inv_reach[OF assms(1)])
  have "\<not> tok s x" for x
    using assms(2) unfolding quiescent_def tok_def pre_tok_def exp_tok_def by simp
  then have "beta s \<le> chromatic_num V" using i unfolding inv_def invB_def by blast
  moreover have "chromatic_num V \<le> beta s" using i unfolding inv_def invA_def by blast
  ultimately show ?thesis by simp
qed

section \<open>Theorem 6.1, part 2: termination under any schedule\<close>

fun stw :: "'a stage \<Rightarrow> nat \<times> nat" where
  "stw Taken = (5, 0)"
| "stw (Snap _) = (4, 0)"
| "stw (Checked _) = (3, 0)"
| "stw (Read _) = (2, 0)"
| "stw (Expanding \<sigma>) = (1, card \<sigma>)"

definition wP :: "'a astate \<Rightarrow> nat \<times> nat \<times> nat" where
  "wP x = (card (fst x), 6, 0)"

definition wA :: "'a astate \<times> 'a stage \<Rightarrow> nat \<times> nat \<times> nat" where
  "wA e = (card (fst (fst e)), stw (snd e))"

definition weight :: "'a bst \<Rightarrow> (nat \<times> nat \<times> nat) multiset" where
  "weight s = image_mset wP (pend s) + image_mset wA (act s)"

abbreviation word :: "((nat \<times> nat \<times> nat) \<times> (nat \<times> nat \<times> nat)) set" where
  "word \<equiv> less_than <*lex*> (less_than <*lex*> less_than)"

lemma wf_word: "wf word"
  by (intro wf_lex_prod wf_less_than)

lemma mult_replace:
  assumes a: "a \<in># A" and K: "\<forall>k\<in>#K. (k, f a) \<in> r"
  shows "(image_mset f (A - {#a#}) + K + C, image_mset f A + C) \<in> mult r"
proof -
  have "A = add_mset a (A - {#a#})" using a by simp
  then have "image_mset f A = image_mset f (add_mset a (A - {#a#}))" by (rule arg_cong)
  then have "image_mset f A = add_mset (f a) (image_mset f (A - {#a#}))" by simp
  then have eq: "image_mset f A + C = (image_mset f (A - {#a#}) + C) + {#f a#}" by simp
  have "(image_mset f (A - {#a#}) + C + K, image_mset f (A - {#a#}) + C + {#f a#}) \<in> mult r"
    by (rule one_step_implies_mult) (use K in auto)
  then show ?thesis using eq by (simp add: ac_simps)
qed

lemma finite_pool_item: "item_ok x \<Longrightarrow> finite (fst x)"
  using item_ok_V finite_V finite_subset by blast

lemma weight_dec:
  assumes st: "bstep s s'" and iA: "invA s"
  shows "(weight s', weight s) \<in> mult word"
proof -
  have pendA: "\<forall>x\<in>#pend s. item_ok x" and actA: "\<forall>e\<in>#act s. ent_ok (beta s) e"
    using iA unfolding invA_def by auto
  from st show ?thesis
  proof (cases rule: bstep.cases)
    case (take x)
    have "weight s' = image_mset wP (pend s - {#x#}) + {#wA (x, Taken)#} + image_mset wA (act s)"
      using take(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wP (pend s - {#x#}) + {#wA (x, Taken)#} + image_mset wA (act s),
                    image_mset wP (pend s) + image_mset wA (act s)) \<in> mult word"
      by (rule mult_replace[OF take(2)]) (simp add: wA_def wP_def)
    ultimately show ?thesis unfolding weight_def by simp
  next
    case (final P R)
    have "weight s' = image_mset wA (act s - {#((P, R), Taken)#}) + {#} + image_mset wP (pend s)"
      using final(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Taken)#}) + {#} + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF final(2)]) simp
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (snap P R)
    have "weight s' = image_mset wA (act s - {#((P, R), Taken)#}) + {#wA ((P, R), Snap (beta s))#}
                      + image_mset wP (pend s)"
      using snap(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Taken)#}) + {#wA ((P, R), Snap (beta s))#}
                      + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF snap(2)]) (simp add: wA_def)
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (bound_cut P R b)
    have "weight s' = image_mset wA (act s - {#((P, R), Snap b)#}) + {#} + image_mset wP (pend s)"
      using bound_cut(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Snap b)#}) + {#} + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF bound_cut(2)]) simp
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (bound_pass P R b)
    have "weight s' = image_mset wA (act s - {#((P, R), Snap b)#}) + {#wA ((P, R), Checked b)#}
                      + image_mset wP (pend s)"
      using bound_pass(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Snap b)#}) + {#wA ((P, R), Checked b)#}
                      + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF bound_pass(2)]) (simp add: wA_def)
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (table_cut P R b e)
    have "weight s' = image_mset wA (act s - {#((P, R), Checked b)#}) + {#} + image_mset wP (pend s)"
      using table_cut(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Checked b)#}) + {#} + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF table_cut(2)]) simp
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (table_pass P R b)
    have "weight s' = image_mset wA (act s - {#((P, R), Checked b)#}) + {#wA ((P, R), Read b)#}
                      + image_mset wP (pend s)"
      using table_pass(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Checked b)#}) + {#wA ((P, R), Read b)#}
                      + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF table_pass(2)]) (simp add: wA_def)
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (claim P R b \<sigma>)
    have "weight s' = image_mset wA (act s - {#((P, R), Read b)#}) + {#wA ((P, R), Expanding \<sigma>)#}
                      + image_mset wP (pend s)"
      using claim(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Read b)#}) + {#wA ((P, R), Expanding \<sigma>)#}
                      + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF claim(2)]) (simp add: wA_def)
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (expand P R \<sigma> M)
    have e: "ent_ok (beta s) ((P, R), Expanding \<sigma>)" using actA expand(2) by blast
    then have ok: "item_ok (P, R)" and ne: "P \<noteq> {}" and sub: "\<sigma> \<subseteq> MIS_P P"
      unfolding ent_ok_def by auto
    have finP: "finite P" using finite_pool_item[OF ok] by simp
    have M: "M \<in> MIS_P P" using sub expand(3) by blast
    have "M \<noteq> {}" by (rule MIS_P_nonempty[OF ne M])
    then have "P - M \<subset> P" using MIS_P_subset[OF M] by blast
    then have cP: "card (P - M) < card P" by (rule psubset_card_mono[OF finP])
    have "finite \<sigma>" using sub finP unfolding MIS_P_def by (auto intro: finite_subset[of _ "Pow P"])
    then have cs: "card (\<sigma> - {M}) < card \<sigma>" using expand(3) by (rule card_Diff1_less)
    have "weight s' = image_mset wA (act s - {#((P, R), Expanding \<sigma>)#})
                      + {#wA ((P, R), Expanding (\<sigma> - {M})), wP (P - M, R @ [M])#}
                      + image_mset wP (pend s)"
      using expand(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Expanding \<sigma>)#})
                      + {#wA ((P, R), Expanding (\<sigma> - {M})), wP (P - M, R @ [M])#}
                      + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF expand(2)]) (use cP cs in \<open>simp add: wA_def wP_def\<close>)
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  next
    case (finish P R)
    have "weight s' = image_mset wA (act s - {#((P, R), Expanding {})#}) + {#} + image_mset wP (pend s)"
      using finish(1) unfolding weight_def by (simp add: ac_simps)
    moreover have "(image_mset wA (act s - {#((P, R), Expanding {})#}) + {#} + image_mset wP (pend s),
                    image_mset wA (act s) + image_mset wP (pend s)) \<in> mult word"
      by (rule mult_replace[OF finish(2)]) simp
    ultimately show ?thesis unfolding weight_def by (simp add: ac_simps)
  qed
qed

theorem bnb_terminates: "wf {(s', s). s \<in> BReach \<and> bstep s s'}"
proof (rule wf_subset[OF wf_inv_image[OF wf_mult[OF wf_word]], of _ weight])
  show "{(s', s). s \<in> BReach \<and> bstep s s'} \<subseteq> inv_image (mult word) weight"
  proof (rule subsetI)
    fix p assume "p \<in> {(s', s). s \<in> BReach \<and> bstep s s'}"
    then obtain s' s where p: "p = (s', s)" and r: "s \<in> BReach" and st: "bstep s s'" by blast
    have "invA s" using inv_reach[OF r] unfolding inv_def by simp
    then have "(weight s', weight s) \<in> mult word" by (rule weight_dec[OF st])
    then show "p \<in> inv_image (mult word) weight" using p unfolding inv_image_def by simp
  qed
qed

corollary no_infinite_run: "\<not> (\<exists>f. f 0 = binit \<and> (\<forall>i. bstep (f i) (f (Suc i))))"
proof
  assume "\<exists>f. f 0 = binit \<and> (\<forall>i. bstep (f i) (f (Suc i)))"
  then obtain f where f0: "f 0 = binit" and fs: "\<forall>i. bstep (f i) (f (Suc i))" by blast
  have r: "f i \<in> BReach" for i
    by (induction i) (use f0 fs BReach_init BReach_step in auto)
  have "\<forall>i. (f (Suc i), f i) \<in> {(s', s). s \<in> BReach \<and> bstep s s'}" using r fs by simp
  then have "\<exists>f. \<forall>i. (f (Suc i), f i) \<in> {(s', s). s \<in> BReach \<and> bstep s s'}" by (rule exI[of _ f])
  then show False using bnb_terminates by (simp add: wf_iff_no_infinite_down_chain)
qed

text \<open>Progress: a state that is not quiescent always has an enabled event.  So a run stops
  only at quiescence, which is (A1): the algorithm returns only when nothing is pending,
  in transit or being processed.\<close>

lemma progress:
  assumes "\<not> quiescent s"
  shows "\<exists>s'. bstep s s'"
proof (cases "pend s = {#}")
  case False
  then obtain x where "x \<in># pend s" by blast
  then show ?thesis by (blast intro: bstep.take)
next
  case True
  then obtain e where e: "e \<in># act s" using assms unfolding quiescent_def by blast
  obtain P R st where eq: "e = ((P, R), st)" by (metis prod.collapse)
  show ?thesis
  proof (cases st)
    case Taken
    then have m: "((P, R), Taken) \<in># act s" using e eq by simp
    show ?thesis
    proof (cases "P = {}")
      case True
      show ?thesis using bstep.final[OF m True] by blast
    next
      case False
      show ?thesis using bstep.snap[OF m False] by blast
    qed
  next
    case (Snap b)
    then have m: "((P, R), Snap b) \<in># act s" using e eq by simp
    show ?thesis
    proof (cases "b \<le> length R + lb P")
      case True
      show ?thesis using bstep.bound_cut[OF m True] by blast
    next
      case False
      then have "length R + lb P < b" by simp
      show ?thesis using bstep.bound_pass[OF m \<open>length R + lb P < b\<close>] by blast
    qed
  next
    case (Checked b)
    have m: "((P, R), Checked b) \<in># act s" using e eq Checked by simp
    show ?thesis
    proof (cases "\<exists>e'. tab s P = Some e' \<and> e' \<le> length R")
      case True
      then obtain e' where "tab s P = Some e'" "e' \<le> length R" by blast
      then show ?thesis using bstep.table_cut[OF m] by blast
    next
      case False
      then have "\<forall>e'. tab s P = Some e' \<longrightarrow> length R < e'" by auto
      then show ?thesis using bstep.table_pass[OF m] by blast
    qed
  next
    case (Read b)
    then have m: "((P, R), Read b) \<in># act s" using e eq by simp
    show ?thesis using bstep.claim[OF m allowed_size] by blast
  next
    case (Expanding \<sigma>)
    show ?thesis
    proof (cases "\<sigma> = {}")
      case True
      then have m: "((P, R), Expanding {}) \<in># act s" using e eq Expanding by simp
      show ?thesis using bstep.finish[OF m] by blast
    next
      case False
      then obtain M where M: "M \<in> \<sigma>" by blast
      have m: "((P, R), Expanding \<sigma>) \<in># act s" using e eq Expanding by simp
      show ?thesis using bstep.expand[OF m M] by blast
    qed
  qed
qed

section \<open>Theorem 6.1\<close>

theorem bnb_correct:
  "(\<nexists>f. f 0 = binit \<and> (\<forall>i. bstep (f i) (f (Suc i)))) \<and>
   (\<forall>s \<in> BReach. (\<nexists>s'. bstep s s') \<longrightarrow> quiescent s \<and> beta s = chromatic_num V)"
proof (rule conjI)
  show "\<nexists>f. f 0 = binit \<and> (\<forall>i. bstep (f i) (f (Suc i)))" by (rule no_infinite_run)
next
  show "\<forall>s \<in> BReach. (\<nexists>s'. bstep s s') \<longrightarrow> quiescent s \<and> beta s = chromatic_num V"
  proof (intro ballI impI)
  fix s assume r: "s \<in> BReach" and stuck: "\<nexists>s'. bstep s s'"
  have q: "quiescent s" using progress stuck by blast
  then show "quiescent s \<and> beta s = chromatic_num V" using bnb_exact[OF r q] by simp
  qed
qed

end

text \<open>The algorithm of the paper uses the clique number as its lower bound.\<close>

context fixed_graph
begin

lemma bnb_clique: "bnb V E clique_num"
  by unfold_locales (rule clique_le_chromatic)

corollary bnb_clique_correct:
  "(\<nexists>f. f 0 = bnb.binit V \<and> (\<forall>i. bnb.bstep V E clique_num (f i) (f (Suc i)))) \<and>
   (\<forall>s \<in> bnb.BReach V E clique_num. (\<nexists>s'. bnb.bstep V E clique_num s s') \<longrightarrow>
      bnb.quiescent s \<and> beta s = chromatic_num V)"
  by (rule bnb.bnb_correct[OF bnb_clique])

end

end
