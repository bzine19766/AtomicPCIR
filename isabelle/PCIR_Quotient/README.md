# PCIR_Quotient: Isabelle/HOL session for "Configuration Quotients and Exact Reductions for Graph Coloring"

    cd ..            # the isabelle/ folder, which also holds PCIR_Proofs
    isabelle build -d PCIR_Proofs -d PCIR_Quotient PCIR_Quotient

Parent session: MIS_Cover (folder PCIR_Proofs), plus HOL-Library. Written for Isabelle2025-2.
Status: builds without errors; no sorry, oops or quick_and_dirty.

| theory | paper |
|---|---|
| Quotient_Principle | Def. 4.1, Thm 4.2 (quotient principle, abstract LTS with costs) |
| Atomic_PCIR | Def. 3.1, Thm 3.2 (reachable states, tree, depth), Thm 3.3 (contraction) |
| Quotient_PCIR | Lemma 2.2, Cor 4.3, Def. of T_Q, Thm 4.5 (distance = chi), Prop 4.6 |
| Exact_Reductions | Thm 6.3 (pivot rule), Thm 6.4 (size rule), omega <= chi |
| Minor_Reductions | Prop 6.2 (exact selections), Thm 6.3 (elements), Prop 6.5 (star) |
| Broom | Prop 6.6 (partial listings are not exact) |
| Release_PCIR | Def. 5.4, Thm 5.5 (correctness of release, any catalogue) |
| Layer_BHK, Zeta_Transform | Thm 5.7 (a_k counts covers; k-colorable iff a_k > 0), fast zeta transform |
| Moon_Moser | Moon-Moser bound, Thm 5.2 (state and step counts, 2.4423) |
| Byskov, K5_Tight | Byskov's Thm 5, Thm 5.6 (step sum <= (n+1) 80^(n/5), 2.4023), tightness on K5 copies |
| Minor_PCIR | Props 5.1 and 5.3, Cor 7.4 (Algorithm 2 of PCIR) |
| Paw_Quotient | Remark 3.4 (not weakly bisimilar), Paw: 16 atomic, 8 quotient states |
| Text_Examples | Paw: 6 terminal states, 12 optimal colorings, 4 pivot pools; 4x4 queen graph |
| Branch_Bound | Algorithm 1, Lemma 7.1, Thm 7.2 (exact and terminating under any schedule) |
| Atomic_Table | Remark 7.3 (atomic table: each pool expanded at most n times) |

Table 8 of the paper maps each result to its Isabelle names.
