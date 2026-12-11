theory Atomic_Table
  imports Branch_Bound
begin

text \<open>
  Remark 6.2 of "Configuration Quotients for Graph Coloring" (atomicity of the table), second
  half: if the conditional update "if D[P] > d then D[P] := d" is atomic and a worker
  expands only after it succeeds, the values of D[P] strictly decrease within {0, ..., n-1},
  and each pool is expanded at most n times.

  The model is Algorithm 1 of Branch_Bound, in which every claim (the write of D[P] and the
  start of the expansion) must pass the atomic test.
\<close>

context bnb
begin

definition claim_any :: "'a bst \<Rightarrow> 'a bst \<Rightarrow> bool" where
  "claim_any s s' \<longleftrightarrow> (\<exists>P R b \<sigma>. ((P, R), Read b) \<in># act s \<and> allowed P (b - 1 - length R) \<sigma> \<and>
     s' = s\<lparr>act := add_mset ((P, R), Expanding \<sigma>) (act s - {#((P, R), Read b)#}),
             tab := (tab s)(P := Some (length R))\<rparr>)"

definition claim_on :: "'a set \<Rightarrow> 'a bst \<Rightarrow> 'a bst \<Rightarrow> bool" where
  "claim_on P s s' \<longleftrightarrow> (\<exists>R b \<sigma>. ((P, R), Read b) \<in># act s \<and> allowed P (b - 1 - length R) \<sigma> \<and>
     (\<forall>e. tab s P = Some e \<longrightarrow> length R < e) \<and>
     s' = s\<lparr>act := add_mset ((P, R), Expanding \<sigma>) (act s - {#((P, R), Read b)#}),
             tab := (tab s)(P := Some (length R))\<rparr>)"

text \<open>Steps of the atomic variant: every step of Algorithm 1 that is not a claim, and the
  claims whose conditional update succeeds.\<close>

definition bstep_at :: "'a bst \<Rightarrow> 'a bst \<Rightarrow> bool" where
  "bstep_at s s' \<longleftrightarrow> (bstep s s' \<and> \<not> claim_any s s') \<or> (\<exists>P. claim_on P s s')"

lemma claim_on_bstep: "claim_on P s s' \<Longrightarrow> bstep s s'"
  unfolding claim_on_def by (auto intro: bstep.claim)

lemma bstep_at_bstep: "bstep_at s s' \<Longrightarrow> bstep s s'"
  unfolding bstep_at_def using claim_on_bstep by blast

lemma tab_change: "bstep s s' \<Longrightarrow> tab s' \<noteq> tab s \<Longrightarrow> claim_any s s'"
  by (induction rule: bstep.induct) (auto simp: claim_any_def)

lemma claim_on_changes: "claim_on P s s' \<Longrightarrow> tab s' P \<noteq> tab s P"
  unfolding claim_on_def by (cases "tab s P") auto

lemma tab_same:
  assumes st: "bstep_at s s'" and nc: "\<not> claim_on P s s'"
  shows "tab s' P = tab s P"
proof (cases "bstep s s' \<and> \<not> claim_any s s'")
  case True
  then show ?thesis using tab_change by metis
next
  case False
  then obtain P' where c: "claim_on P' s s'" using st unfolding bstep_at_def by blast
  have ne: "P \<noteq> P'"
  proof
    assume "P = P'"
    then show False using c nc by simp
  qed
  obtain R b \<sigma> where "s' = s\<lparr>act := add_mset ((P', R), Expanding \<sigma>) (act s - {#((P', R), Read b)#}),
                     tab := (tab s)(P' := Some (length R))\<rparr>"
    using c unfolding claim_on_def by blast
  then show ?thesis using ne by simp
qed

lemma reach_invA: "bstep\<^sup>*\<^sup>* binit s \<Longrightarrow> invA s"
proof (induction rule: rtranclp_induct)
  case base
  then show ?case by (rule invA_init)
next
  case (step y z)
  then show ?case using invA_step by blast
qed

lemma BReach_invA: "s \<in> BReach \<Longrightarrow> invA s"
  unfolding BReach_def using reach_invA by simp

theorem claim_decreases:
  assumes r: "s \<in> BReach" and c: "claim_on P s s'"
  shows "\<exists>d. tab s' P = Some d \<and> d < card V \<and> (\<forall>e. tab s P = Some e \<longrightarrow> d < e)"
proof -
  obtain R b \<sigma> where mem: "((P, R), Read b) \<in># act s" and lt: "\<forall>e. tab s P = Some e \<longrightarrow> length R < e"
    and s': "s' = s\<lparr>act := add_mset ((P, R), Expanding \<sigma>) (act s - {#((P, R), Read b)#}),
                     tab := (tab s)(P := Some (length R))\<rparr>"
    using c unfolding claim_on_def by blast
  have "ent_ok (beta s) ((P, R), Read b)" using BReach_invA[OF r] mem unfolding invA_def by blast
  then have ok: "item_ok (P, R)" and ne: "P \<noteq> {}" unfolding ent_ok_def by auto
  then have rm: "rmis R" and P: "P = pool R" unfolding item_ok_def by auto
  have "finite P" using finite_V item_ok_V[OF ok] by (auto intro: finite_subset)
  then have "0 < card P" using ne by auto
  moreover have "length R + card P \<le> card V" using rmis_length_bound[OF rm] P by simp
  ultimately have "length R < card V" by simp
  then show ?thesis using lt s' by simp
qed

lemma bstep_at_BReach: "s \<in> BReach \<Longrightarrow> bstep_at s s' \<Longrightarrow> s' \<in> BReach"
  using BReach_step bstep_at_bstep by blast

definition tab_measure :: "'a set \<Rightarrow> 'a bst \<Rightarrow> nat" where
  "tab_measure P s = (case tab s P of None \<Rightarrow> card V | Some e \<Rightarrow> e)"

lemma claims_bound_gen:
  assumes f0: "f 0 = binit" and run: "\<forall>i<k. bstep_at (f i) (f (Suc i))"
  shows "f k \<in> BReach \<and> card {i. i < k \<and> claim_on P (f i) (f (Suc i))} + tab_measure P (f k) \<le> card V"
  using run
proof (induction k)
  case 0
  then show ?case using f0 BReach_init by (simp add: tab_measure_def binit_def)
next
  case (Suc k)
  then have IH: "f k \<in> BReach \<and> card {i. i < k \<and> claim_on P (f i) (f (Suc i))} + tab_measure P (f k) \<le> card V"
    by simp
  have st: "bstep_at (f k) (f (Suc k))" using Suc.prems by simp
  have r': "f (Suc k) \<in> BReach" using bstep_at_BReach IH st by blast
  show ?case
  proof (cases "claim_on P (f k) (f (Suc k))")
    case True
    have set: "{i. i < Suc k \<and> claim_on P (f i) (f (Suc i))} = insert k {i. i < k \<and> claim_on P (f i) (f (Suc i))}"
      using True by (auto simp: less_Suc_eq)
    have cs: "card {i. i < Suc k \<and> claim_on P (f i) (f (Suc i))} = Suc (card {i. i < k \<and> claim_on P (f i) (f (Suc i))})"
      unfolding set by simp
    obtain d where d: "tab (f (Suc k)) P = Some d" "d < card V" "\<forall>e. tab (f k) P = Some e \<longrightarrow> d < e"
      using claim_decreases IH True by blast
    have "tab_measure P (f (Suc k)) < tab_measure P (f k)"
      using d unfolding tab_measure_def by (cases "tab (f k) P") auto
    then show ?thesis using r' IH cs by simp
  next
    case False
    have set: "{i. i < Suc k \<and> claim_on P (f i) (f (Suc i))} = {i. i < k \<and> claim_on P (f i) (f (Suc i))}"
      using False by (auto simp: less_Suc_eq)
    have "tab_measure P (f (Suc k)) = tab_measure P (f k)"
      using tab_same[OF st False] unfolding tab_measure_def by simp
    then show ?thesis using r' IH set by simp
  qed
qed

theorem expansions_at_most_n:
  assumes "f 0 = binit" and "\<forall>i<k. bstep_at (f i) (f (Suc i))"
  shows "card {i. i < k \<and> claim_on P (f i) (f (Suc i))} \<le> card V"
  using claims_bound_gen[OF assms, of P] by simp

end

end
