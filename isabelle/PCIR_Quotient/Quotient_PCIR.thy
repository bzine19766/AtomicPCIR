theory Quotient_PCIR
  imports Atomic_PCIR
begin

text \<open>
  Sections 2 and 4 of "Configuration Quotients for Graph Coloring": the MIS recurrence,
  the projections of Corollary 4.3, the quotient system T_Q, Theorem 4.5 (distance is
  chromatic number) and Proposition 4.6 (no coarser labelled quotient).
\<close>

context fixed_graph
begin

section \<open>Lemma 2.1: MIS recurrence\<close>

theorem mis_recurrence_lower:
  assumes PV: "P \<subseteq> V" and M: "M \<in> MIS_P P"
  shows "chromatic_num P \<le> 1 + chromatic_num (P - M)"
proof (cases "M = {}")
  case True
  then show ?thesis by simp
next
  case False
  have "P - M \<subseteq> V" using PV by blast
  then obtain Rs where val: "is_valid_coloring (P - M) Rs" and len: "length Rs = chromatic_num (P - M)"
    using chromatic_num_attained by blast
  have ind: "is_indep M" using MIS_P_max[OF M] unfolding is_maximal_indep_def by blast
  have "is_valid_coloring P (Rs @ [M])"
    by (rule valid_coloring_snoc[OF val ind False MIS_P_subset[OF M]])
  from chromatic_num_le[OF this] show ?thesis using len by simp
qed

text \<open>Second part: any chosen class S of a k-coloring extends to a maximal independent
  set whose removal leaves a (k-1)-colorable graph.\<close>

theorem mis_recurrence_class:
  assumes PV: "P \<subseteq> V" and val: "is_valid_coloring P Rs" and S: "S \<in> set Rs"
  shows "\<exists>M \<in> MIS_P P. S \<subseteq> M \<and> chromatic_num (P - M) \<le> length Rs - 1"
proof -
  have Sind: "is_indep S" and SP: "S \<subseteq> P"
    using val S unfolding is_valid_coloring_def by auto
  obtain M where M: "M \<in> MIS_P P" and SM: "S \<subseteq> M"
    using independent_set_extension[OF PV SP Sind] by blast
  define Rf where "Rf = filter (\<lambda>C. C - M \<noteq> {}) Rs"
  have v: "is_valid_coloring (P - M) (map (\<lambda>C. C - M) Rf)"
    by (rule valid_coloring_remove[OF val Rf_def])
  have "length Rf < length Rs"
    unfolding Rf_def using S SM by (intro length_filter_less) auto
  then have "length (map (\<lambda>C. C - M) Rf) \<le> length Rs - 1" by simp
  with chromatic_num_le[OF v] have "chromatic_num (P - M) \<le> length Rs - 1" by linarith
  with M SM show ?thesis by blast
qed

section \<open>Corollary 4.3: projections\<close>

text \<open>Classical PCIR with labelled steps: an add step is labelled by its vertex, a commit
  step by its class.  Its final states are the terminal configurations.\<close>

inductive lstep :: "'a config \<Rightarrow> 'a + 'a set \<Rightarrow> 'a config \<Rightarrow> bool" where
  lAdd: "v \<in> C \<Longrightarrow> lstep (P, R, I, C) (Inl v) (P, R, insert v I, candidate_set P (insert v I))"
| lCommit: "\<lbrakk> C = {}; I \<noteq> {}; is_maximal_indep P I \<rbrakk>
     \<Longrightarrow> lstep (P, R, I, C) (Inr I) (P - I, R @ [I], {}, P - I)"

lemma lstep_step: "lstep \<Gamma> a \<Gamma>' \<Longrightarrow> \<Gamma> \<rightarrow>G \<Gamma>'"
proof (induction rule: lstep.induct)
  case (lAdd v C P R I)
  have "(P, R, I, C) \<rightarrow>G (P, R, I \<union> {v}, candidate_set P (I \<union> {v}))"
    using lAdd by (rule step.Add) (rule refl)
  then show ?case by simp
next
  case (lCommit C I P R)
  then show ?case by (rule step.Commit)
qed

lemma step_lstep: "\<Gamma> \<rightarrow>G \<Gamma>' \<Longrightarrow> \<exists>a. lstep \<Gamma> a \<Gamma>'"
proof (induction rule: step.induct)
  case Add
  then show ?case by (auto intro: lstep.lAdd)
next
  case Commit
  then show ?case by (auto intro: lstep.lCommit)
qed

lemma ReachG_closed: "closed lstep ReachG"
  unfolding closed_def
proof (intro ballI allI impI)
  fix s a s' assume s: "s \<in> ReachG" and st: "lstep s a s'"
  from s have "\<Gamma>0 \<rightarrow>G* s" unfolding ReachG_def by simp
  moreover have "s \<rightarrow>G s'" using st by (rule lstep_step)
  ultimately have "\<Gamma>0 \<rightarrow>G* s'" by (rule rtranclp.rtrancl_into_rtrancl)
  then show "s' \<in> ReachG" unfolding ReachG_def by simp
qed

lemma ReachG_form:
  assumes "\<Gamma> \<in> ReachG"
  obtains R I where "\<Gamma> = (pool R, R, I, candidate_set (pool R) I)" "rmis R" "I \<subseteq> pool R" "is_indep I"
  using assms reachable_characterisation unfolding reach_form_def by blast

text \<open>(P, R, I, C) \<mapsto> (R, I) is injective on reachable configurations: removing P and C
  saves memory, not states.\<close>

theorem proj_RI_inj: "inj_on (\<lambda>(P, R, I, C). (R, I)) ReachG"
proof (rule inj_onI)
  fix x y assume x: "x \<in> ReachG" and y: "y \<in> ReachG"
    and eq: "(\<lambda>(P, R, I, C). (R, I)) x = (\<lambda>(P, R, I, C). (R, I)) y"
  from x obtain R I where "x = (pool R, R, I, candidate_set (pool R) I)" by (rule ReachG_form)
  moreover from y obtain R' I' where "y = (pool R', R', I', candidate_set (pool R') I')"
    by (rule ReachG_form)
  ultimately show "x = y" using eq by auto
qed

text \<open>(P, R, I, C) \<mapsto> (P, I) is future-determining on reachable configurations (F3).\<close>

theorem proj_PI_future_determining:
  "future_determining lstep is_terminal ReachG (\<lambda>(P, R, I, C). (P, I))"
  unfolding future_determining_def
proof (intro ballI impI)
  fix s t assume s: "s \<in> ReachG" and t: "t \<in> ReachG"
    and eq: "(\<lambda>(P, R, I, C). (P, I)) s = (\<lambda>(P, R, I, C). (P, I)) t"
  from s obtain R I where s_eq: "s = (pool R, R, I, candidate_set (pool R) I)" by (rule ReachG_form)
  from t obtain R' I' where t_eq: "t = (pool R', R', I', candidate_set (pool R') I')"
    by (rule ReachG_form)
  from eq s_eq t_eq have PP: "pool R' = pool R" and II: "I' = I" by auto
  define P where "P = pool R"
  have s': "s = (P, R, I, candidate_set P I)" and t': "t = (P, R', I, candidate_set P I)"
    using s_eq t_eq PP II P_def by auto
  show "(is_terminal s \<longleftrightarrow> is_terminal t) \<and>
        (\<forall>a s'. lstep s a s' \<longrightarrow>
           (\<exists>t'. lstep t a t' \<and> (\<lambda>(P, R, I, C). (P, I)) s' = (\<lambda>(P, R, I, C). (P, I)) t'))"
  proof (intro conjI allI impI)
    show "is_terminal s \<longleftrightarrow> is_terminal t" using s' t' by (simp add: is_terminal_def)
  next
    fix a s'' assume st: "lstep s a s''"
    show "\<exists>t'. lstep t a t' \<and> (\<lambda>(P, R, I, C). (P, I)) s'' = (\<lambda>(P, R, I, C). (P, I)) t'"
      using st unfolding s'
    proof (cases rule: lstep.cases)
      case (lAdd v)
      then show ?thesis unfolding t' by (auto intro: lstep.lAdd)
    next
      case lCommit
      then show ?thesis unfolding t' by (auto intro: lstep.lCommit)
    qed
  qed
qed

text \<open>(P, R) \<mapsto> P is future-determining for T_A; it holds even on all states.\<close>

theorem proj_P_future_determining: "future_determining astep aterminal S fst"
  unfolding future_determining_def
proof (intro ballI impI conjI allI)
  fix s t :: "'a astate" assume eq: "fst s = fst t"
  then show "aterminal s \<longleftrightarrow> aterminal t" by (simp add: aterminal_def)
next
  fix s t s' :: "'a astate" and a assume eq: "fst s = fst t" and st: "astep s a s'"
  then obtain P R where s: "s = (P, R)" and s': "s' = (P - a, R @ [a])"
    and c: "P \<noteq> {}" "a \<in> MIS_P P" by (blast elim: astep_elim)
  obtain R' where t: "t = (P, R')" using eq s by (cases t) auto
  have "astep t a (P - a, R' @ [a])" unfolding t using c by (rule astep.intros)
  then show "\<exists>t'. astep t a t' \<and> fst s' = fst t'" using s' by force
qed

section \<open>The quotient system T_Q\<close>

inductive qstepP :: "'a set \<Rightarrow> 'a set \<Rightarrow> 'a set \<Rightarrow> bool" where
  qcommit: "\<lbrakk> P \<noteq> {}; M \<in> MIS_P P \<rbrakk> \<Longrightarrow> qstepP P M (P - M)"

definition qfin :: "'a set \<Rightarrow> bool" where
  "qfin P \<longleftrightarrow> P = {}"

definition ReachQ :: "'a set set" where
  "ReachQ = fst ` ReachA"

lemma ReachQ_eq: "ReachQ = {pool R | R. rmis R}"
  unfolding ReachQ_def ReachA_eq rmis_sequences_def image_image setcompr_eq_image by simp

lemma qstepP_iff: "qstepP P M P' \<longleftrightarrow> P \<noteq> {} \<and> M \<in> MIS_P P \<and> P' = P - M"
  by (auto elim: qstepP.cases intro: qstepP.intros)

text \<open>T_Q is the quotient of the reachable part of T_A by @{term fst}: its steps and its
  final states are those of the general construction.\<close>

theorem TQ_is_quotient_step: "qstep astep ReachA fst P M P' \<longleftrightarrow> P \<in> ReachQ \<and> qstepP P M P'"
proof
  assume "qstep astep ReachA fst P M P'"
  then obtain s s' where sR: "s \<in> ReachA" and st: "astep s M s'" and ps: "fst s = P"
    and ps': "fst s' = P'"
    unfolding qstep_def by blast
  from st obtain Q R where se: "s = (Q, R)" and se': "s' = (Q - M, R @ [M])"
    and c: "Q \<noteq> {}" "M \<in> MIS_P Q"
    by (blast elim: astep_elim)
  have PQ: "P = Q" "P' = Q - M" using ps ps' se se' by auto
  have "P \<in> ReachQ" unfolding ReachQ_def using sR ps by blast
  moreover have "qstepP P M P'" unfolding PQ using c by (rule qstepP.intros)
  ultimately show "P \<in> ReachQ \<and> qstepP P M P'" by blast
next
  assume "P \<in> ReachQ \<and> qstepP P M P'"
  then obtain R where sR: "(P, R) \<in> ReachA" and c: "P \<noteq> {}" "M \<in> MIS_P P" and P': "P' = P - M"
    unfolding ReachQ_def by (force simp: qstepP_iff)
  have "astep (P, R) M (P - M, R @ [M])" using c by (rule astep.intros)
  then show "qstep astep ReachA fst P M P'" unfolding qstep_def using sR P' by force
qed

theorem TQ_is_quotient_final: "qfinal aterminal ReachA fst P \<longleftrightarrow> P \<in> ReachQ \<and> qfin P"
  unfolding qfinal_def ReachQ_def aterminal_def qfin_def by auto

text \<open>Accepted label sequences from (P, R) in T_A are those from P in T_Q, for every R.\<close>

lemma accepts_A_Q: "accepts astep aterminal (P, R) ls \<longleftrightarrow> accepts qstepP qfin P ls"
proof (induction ls arbitrary: P R)
  case Nil
  have "accepts astep aterminal (P, R) [] \<longleftrightarrow> P = {}"
    by (auto simp: aterminal_def elim: accepts.cases intro: accepts.accepts_final)
  moreover have "accepts qstepP qfin P [] \<longleftrightarrow> P = {}"
    by (auto simp: qfin_def elim: accepts.cases intro: accepts.accepts_final)
  ultimately show ?case by simp
next
  case (Cons a ls)
  show ?case
  proof
    assume "accepts astep aterminal (P, R) (a # ls)"
    then obtain y where s: "astep (P, R) a y" and r: "accepts astep aterminal y ls"
      by (auto elim: accepts.cases)
    from s have y: "y = (P - a, R @ [a])" and c: "P \<noteq> {}" "a \<in> MIS_P P" by (auto simp: astep_iff)
    have "accepts qstepP qfin (P - a) ls" using Cons.IH r y by simp
    then show "accepts qstepP qfin P (a # ls)" using c by (blast intro: accepts.intros qstepP.intros)
  next
    assume "accepts qstepP qfin P (a # ls)"
    then obtain P' where s: "qstepP P a P'" and r: "accepts qstepP qfin P' ls"
      by (auto elim: accepts.cases)
    from s have P': "P' = P - a" and c: "P \<noteq> {}" "a \<in> MIS_P P" by (auto simp: qstepP_iff)
    have "accepts astep aterminal (P - a, R @ [a]) ls" using Cons.IH r P' by simp
    then show "accepts astep aterminal (P, R) (a # ls)"
      using c by (blast intro: accepts.intros astep.intros)
  qed
qed

theorem quotient_saves_states: "card ReachQ < card ReachA \<longleftrightarrow> \<not> inj_on fst ReachA"
  unfolding ReachQ_def by (rule quotient_fewer_states[OF finite_ReachA])

section \<open>Theorem 4.5: distance is chromatic number\<close>

lemma accepts_Q_lower:
  assumes "accepts qstepP qfin P ls" "P \<subseteq> V"
  shows "chromatic_num P \<le> length ls"
  using assms
proof (induction rule: accepts.induct)
  case (accepts_final P)
  then show ?case by (simp add: qfin_def chromatic_num_empty)
next
  case (accepts_step P a P' ls)
  from accepts_step.hyps(1) have P': "P' = P - a" and a: "a \<in> MIS_P P" by (auto simp: qstepP_iff)
  have "chromatic_num P' \<le> length ls" using accepts_step.IH accepts_step.prems P' by blast
  moreover have "chromatic_num P \<le> 1 + chromatic_num P'"
    using mis_recurrence_lower[OF accepts_step.prems a] P' by simp
  ultimately show ?case by simp
qed

lemma accepts_Q_attained:
  assumes "P \<subseteq> V"
  shows "\<exists>ls. accepts qstepP qfin P ls \<and> length ls = chromatic_num P"
proof -
  have "finite P" using assms finite_V finite_subset by blast
  then show ?thesis using assms
  proof (induction "card P" arbitrary: P rule: less_induct)
    case less
    show ?case
    proof (cases "P = {}")
      case True
      then show ?thesis by (auto intro: accepts.intros simp: qfin_def chromatic_num_empty)
    next
      case False
      obtain M where M: "M \<in> MIS_P P" and eq: "chromatic_num P = 1 + chromatic_num (P - M)"
        using lemma_8_1_MIS_chromatic_recurrence[OF less.prems(2) False] by blast
      have st: "qstepP P M (P - M)" using False M by (rule qcommit)
      have "astep (P, []) M (P - M, [] @ [M])" using False M by (rule astep.intros)
      then have lt: "card (P - M) < card P" using astep_pool_shrinks less.prems(2) by blast
      obtain ls where "accepts qstepP qfin (P - M) ls" "length ls = chromatic_num (P - M)"
        using less.hyps[OF lt] less.prems by blast
      then show ?thesis using st eq by (auto intro: accepts.accepts_step)
    qed
  qed
qed

definition qdist :: "'a set \<Rightarrow> nat" where
  "qdist P = (LEAST n. \<exists>ls. accepts qstepP qfin P ls \<and> length ls = n)"

theorem distance_is_chromatic_number:
  assumes "P \<subseteq> V"
  shows "qdist P = chromatic_num P"
  unfolding qdist_def
proof (rule Least_equality)
  show "\<exists>ls. accepts qstepP qfin P ls \<and> length ls = chromatic_num P"
    by (rule accepts_Q_attained[OF assms])
next
  fix n assume "\<exists>ls. accepts qstepP qfin P ls \<and> length ls = n"
  then show "chromatic_num P \<le> n" using accepts_Q_lower assms by blast
qed

corollary distance_root: "qdist V = chromatic_num V"
  by (rule distance_is_chromatic_number) simp

text \<open>The same statement as an optimal cost with unit costs, in T_Q and, through the
  quotient principle, in T_A from any reachable state.\<close>

lemma opt_unit_Q:
  assumes "P \<subseteq> V"
  shows "opt qstepP qfin (\<lambda>_. 1) P = ereal (real (chromatic_num P))"
proof -
  have cost: "sum_list (map (\<lambda>_. 1::real) ls) = real (length ls)" for ls :: "'a set list"
    by (induction ls) auto
  show ?thesis
    unfolding opt_def cost
  proof (rule antisym)
    obtain ls where acc: "accepts qstepP qfin P ls" and len: "length ls = chromatic_num P"
      using accepts_Q_attained[OF assms] by blast
    from acc have "ls \<in> {ls. accepts qstepP qfin P ls}" by simp
    then have "(INF ls \<in> {ls. accepts qstepP qfin P ls}. ereal (real (length ls)))
               \<le> ereal (real (length ls))" by (rule INF_lower)
    then show "(INF ls \<in> {ls. accepts qstepP qfin P ls}. ereal (real (length ls)))
               \<le> ereal (real (chromatic_num P))" using len by simp
  next
    show "ereal (real (chromatic_num P))
          \<le> (INF ls \<in> {ls. accepts qstepP qfin P ls}. ereal (real (length ls)))"
      using accepts_Q_lower[OF _ assms] by (auto intro!: INF_greatest)
  qed
qed

theorem opt_unit_A:
  assumes "x \<in> ReachA"
  shows "opt astep aterminal (\<lambda>_. 1) x = ereal (real (chromatic_num (fst x)))"
proof -
  obtain P R where x: "x = (P, R)" by (cases x)
  have "{ls. accepts astep aterminal (P, R) ls} = {ls. accepts qstepP qfin P ls}"
    using accepts_A_Q by blast
  then have "opt astep aterminal (\<lambda>_. 1) (P, R) = opt qstepP qfin (\<lambda>_. 1) P"
    unfolding opt_def by (simp only:)
  moreover have "P \<subseteq> V" using reachA_pool_subset[OF assms] x by simp
  ultimately show ?thesis using opt_unit_Q x by simp
qed

corollary chromatic_number_from_root:
  "opt astep aterminal (\<lambda>_. 1) A0 = ereal (real (chromatic_num V))"
  using opt_unit_A[OF A0_in_ReachA] by (simp add: A0_def)

section \<open>Proposition 4.6: no coarser labelled quotient\<close>

definition lang :: "'a set \<Rightarrow> 'a set list set" where
  "lang P = {ls. accepts qstepP qfin P ls}"

lemma accepts_Q_union: "accepts qstepP qfin P ls \<Longrightarrow> \<Union> (set ls) = P"
proof (induction rule: accepts.induct)
  case (accepts_final s)
  then show ?case by (simp add: qfin_def)
next
  case (accepts_step P a P' ls)
  from accepts_step.hyps(1) have "a \<in> MIS_P P" "P' = P - a" by (auto simp: qstepP_iff)
  then have "a \<subseteq> P" "P' = P - a" using MIS_P_subset by auto
  then show ?case using accepts_step.IH by auto
qed

theorem distinct_pools_distinct_languages:
  assumes "P \<subseteq> V" "P' \<subseteq> V" "lang P = lang P'"
  shows "P = P'"
proof -
  obtain ls where ls: "accepts qstepP qfin P ls" using accepts_Q_attained[OF assms(1)] by blast
  then have "accepts qstepP qfin P' ls" using assms(3) unfolding lang_def by blast
  then show ?thesis using accepts_Q_union ls by metis
qed

theorem no_coarser_quotient:
  assumes fd: "future_determining astep aterminal ReachA \<pi>"
    and x: "x \<in> ReachA" and y: "y \<in> ReachA" and eq: "\<pi> x = \<pi> y"
  shows "fst x = fst y"
proof -
  obtain P R where xe: "x = (P, R)" by (cases x)
  obtain P' R' where ye: "y = (P', R')" by (cases y)
  have "accepts astep aterminal x ls \<longleftrightarrow> accepts astep aterminal y ls" for ls
  proof -
    have "accepts astep aterminal x ls \<longleftrightarrow>
          accepts (qstep astep ReachA \<pi>) (qfinal aterminal ReachA \<pi>) (\<pi> x) ls"
      by (rule quotient_accepts[OF ReachA_closed fd x])
    also have "\<dots> \<longleftrightarrow> accepts (qstep astep ReachA \<pi>) (qfinal aterminal ReachA \<pi>) (\<pi> y) ls"
      using eq by simp
    also have "\<dots> \<longleftrightarrow> accepts astep aterminal y ls"
      by (rule quotient_accepts[OF ReachA_closed fd y, symmetric])
    finally show ?thesis .
  qed
  then have "accepts qstepP qfin P ls \<longleftrightarrow> accepts qstepP qfin P' ls" for ls
    using accepts_A_Q xe ye by simp
  then have "lang P = lang P'" unfolding lang_def by blast
  moreover have "P \<subseteq> V" "P' \<subseteq> V"
    using reachA_pool_subset[OF x] reachA_pool_subset[OF y] xe ye by simp_all
  ultimately show ?thesis using distinct_pools_distinct_languages xe ye by simp
qed

end

end
