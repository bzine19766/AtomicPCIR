theory Quotient_Principle
  imports "HOL-Library.Extended_Real"
begin

text \<open>
  Section 4.1 of "Configuration Quotients for Graph Coloring": the quotient principle
  for an arbitrary labelled transition system.

  A system is given by a step relation @{term "step s a s'"} and a predicate
  @{term final}.  Nothing is assumed about determinism or about the sign of the costs.
  Projections are considered on a set @{term S} of states closed under steps (in the
  applications: the reachable states).
\<close>

section \<open>Label sequences leading to final states\<close>

inductive accepts :: "('s \<Rightarrow> 'l \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's \<Rightarrow> 'l list \<Rightarrow> bool"
  for step :: "'s \<Rightarrow> 'l \<Rightarrow> 's \<Rightarrow> bool" and final :: "'s \<Rightarrow> bool" where
  accepts_final: "final s \<Longrightarrow> accepts step final s []"
| accepts_step: "\<lbrakk> step s a s'; accepts step final s' ls \<rbrakk> \<Longrightarrow> accepts step final s (a # ls)"

text \<open>Optimal cost: infimum of the costs of the finite paths to a final state
  (@{term "\<infinity>"} when there are none).  The cost of a path is the sum of the real
  costs of its labels.\<close>

definition opt :: "('s \<Rightarrow> 'l \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> ('l \<Rightarrow> real) \<Rightarrow> 's \<Rightarrow> ereal" where
  "opt step final c s = (INF ls \<in> {ls. accepts step final s ls}. ereal (sum_list (map c ls)))"

section \<open>Future-determining projections and the quotient system\<close>

definition closed :: "('s \<Rightarrow> 'l \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 's set \<Rightarrow> bool" where
  "closed step S \<longleftrightarrow> (\<forall>s \<in> S. \<forall>a s'. step s a s' \<longrightarrow> s' \<in> S)"

text \<open>Definition 4.1.  Conditions (i) and (ii) for states of @{term S} with equal image.\<close>

definition future_determining ::
  "('s \<Rightarrow> 'l \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> ('s \<Rightarrow> bool) \<Rightarrow> 's set \<Rightarrow> ('s \<Rightarrow> 'q) \<Rightarrow> bool" where
  "future_determining step final S \<pi> \<longleftrightarrow>
     (\<forall>s \<in> S. \<forall>t \<in> S. \<pi> s = \<pi> t \<longrightarrow>
        (final s \<longleftrightarrow> final t) \<and>
        (\<forall>a s'. step s a s' \<longrightarrow> (\<exists>t'. step t a t' \<and> \<pi> s' = \<pi> t')))"

text \<open>The quotient: states @{term "\<pi> ` S"}, a step from the image of s to the image of s'
  for every step from s to s' with s in S, final states @{term "\<pi> ` (S \<inter> Collect final)"}.\<close>

definition qstep :: "('s \<Rightarrow> 'l \<Rightarrow> 's \<Rightarrow> bool) \<Rightarrow> 's set \<Rightarrow> ('s \<Rightarrow> 'q) \<Rightarrow> 'q \<Rightarrow> 'l \<Rightarrow> 'q \<Rightarrow> bool" where
  "qstep step S \<pi> x a y \<longleftrightarrow> (\<exists>s \<in> S. \<exists>s'. step s a s' \<and> \<pi> s = x \<and> \<pi> s' = y)"

definition qfinal :: "('s \<Rightarrow> bool) \<Rightarrow> 's set \<Rightarrow> ('s \<Rightarrow> 'q) \<Rightarrow> 'q \<Rightarrow> bool" where
  "qfinal final S \<pi> x \<longleftrightarrow> (\<exists>s \<in> S. final s \<and> \<pi> s = x)"

text \<open>A future-determining projection is a strong bisimulation respecting final states:
  condition (ii) holds in both directions because equality of images is symmetric.\<close>

lemma future_determining_sym:
  assumes "future_determining step final S \<pi>" "s \<in> S" "t \<in> S" "\<pi> s = \<pi> t" "step t a t'"
  shows "\<exists>s'. step s a s' \<and> \<pi> t' = \<pi> s'"
  using assms unfolding future_determining_def by metis

section \<open>Theorem 4.2 (quotient principle)\<close>

theorem quotient_accepts:
  assumes cl: "closed step S" and fd: "future_determining step final S \<pi>" and sS: "s \<in> S"
  shows "accepts step final s ls \<longleftrightarrow> accepts (qstep step S \<pi>) (qfinal final S \<pi>) (\<pi> s) ls"
proof
  assume "accepts step final s ls"
  then show "accepts (qstep step S \<pi>) (qfinal final S \<pi>) (\<pi> s) ls"
    using sS
  proof (induction rule: accepts.induct)
    case (accepts_final s)
    then show ?case by (auto intro!: accepts.accepts_final simp: qfinal_def)
  next
    case (accepts_step s a s' ls)
    have s'S: "s' \<in> S" using cl accepts_step.hyps(1) accepts_step.prems
      unfolding closed_def by blast
    have "qstep step S \<pi> (\<pi> s) a (\<pi> s')"
      unfolding qstep_def using accepts_step.hyps(1) accepts_step.prems by blast
    then show ?case using accepts_step.IH[OF s'S] by (rule accepts.accepts_step)
  qed
next
  assume "accepts (qstep step S \<pi>) (qfinal final S \<pi>) (\<pi> s) ls"
  then show "accepts step final s ls"
    using sS
  proof (induction ls arbitrary: s rule: list.induct)
    case Nil
    then obtain t where "t \<in> S" "final t" "\<pi> t = \<pi> s"
      by (auto elim: accepts.cases simp: qfinal_def)
    then have "final s" using fd Nil.prems(2) unfolding future_determining_def by metis
    then show ?case by (rule accepts.accepts_final)
  next
    case (Cons a ls)
    from Cons.prems(1) obtain y where q: "qstep step S \<pi> (\<pi> s) a y"
      and rest: "accepts (qstep step S \<pi>) (qfinal final S \<pi>) y ls"
      by (auto elim: accepts.cases)
    from q obtain t t' where tS: "t \<in> S" and st: "step t a t'" and pt: "\<pi> t = \<pi> s"
      and pt': "\<pi> t' = y"
      unfolding qstep_def by blast
    obtain s' where ss: "step s a s'" and ps: "\<pi> t' = \<pi> s'"
      using fd tS Cons.prems(2) pt st unfolding future_determining_def by metis
    have s'S: "s' \<in> S" using cl Cons.prems(2) ss unfolding closed_def by blast
    have "accepts step final s' ls"
      using Cons.IH[of s'] rest pt' ps s'S by simp
    with ss show ?case by (rule accepts.accepts_step)
  qed
qed

corollary quotient_opt:
  assumes "closed step S" "future_determining step final S \<pi>" "s \<in> S"
  shows "opt step final c s = opt (qstep step S \<pi>) (qfinal final S \<pi>) c (\<pi> s)"
proof -
  have "{ls. accepts step final s ls} = {ls. accepts (qstep step S \<pi>) (qfinal final S \<pi>) (\<pi> s) ls}"
    using quotient_accepts[OF assms] by blast
  then show ?thesis unfolding opt_def by (simp only:)
qed

text \<open>The quotient has strictly fewer states exactly when the projection is not injective.\<close>

theorem quotient_fewer_states:
  assumes "finite S"
  shows "card (\<pi> ` S) < card S \<longleftrightarrow> \<not> inj_on \<pi> S"
  using card_image_le[OF assms, of \<pi>] inj_on_iff_eq_card[OF assms, of \<pi>] by linarith

text \<open>An injective projection (a \<^emph>\<open>derivable\<close> component removed) gives a quotient
  with the same number of states.\<close>

corollary quotient_same_states:
  assumes "inj_on \<pi> S"
  shows "card (\<pi> ` S) = card S"
  using card_image[OF assms] .

end
