# Atomic PCIR: Configuration Quotients and Exact Reductions for Graph Coloring

**Authors**

- **Zine El Abidine Bouneb**, University of Oum El Bouaghi, Algeria (bouneb.zineabidine@univ-oeb.dz)
- **Jim Woodcock**, University of York, UK (jim.woodcock@york.ac.uk)

Draft, December 2026 (version 5).

This repository accompanies the follow-up paper. The original PCIR semantics paper has its own
repository, [`PCIR-Proofs`](https://github.com/bzine19766/PCIR-Proofs); its Isabelle session `MIS_Cover` is
included here under `isabelle/PCIR_Proofs/` as the parent session.

## Abstract

PCIR is a mechanized configuration semantics for exact graph coloring. A search state is a
tuple (P, R, I, C), and color classes are maximal independent sets (MISs) built one vertex at a
time. We ask which components of that tuple are needed, and what removing each one gains. We
answer with three successive systems:

- **Atomic PCIR**, with states (P, R), contracts the construction of an MIS into one step.
  It has exactly one state per residual MIS sequence and commits the same sequences as PCIR.
- **Quotient PCIR**, with states P, also forgets the history R. It has at most 2^n states, and
  the distance from V to the empty set is the chromatic number.
- **Exact reductions.** A pivot rule and a size rule each preserve the chromatic number. A
  counterexample shows that they must not be applied together at the same state.

A branch and bound that combines these rules with a clique bound is exact under any fair
schedule, even when workers read an outdated incumbent. For worst-case time, the quotient gives
Lawler's bound O\*(2.4423^n), and a *release* rule lowers it to Byskov's O(2.4023^n). Every result
proved in the paper is machine-checked in Isabelle/HOL. We claim no new exponent.

**Keywords:** graph coloring; transition systems; quotient; bisimulation; maximal independent
sets; branch and bound.

## Repository layout

This repository holds the Isabelle/HOL proofs and the Python program. The paper itself (LaTeX
and PDF) is not included.

| Folder | Contents |
|---|---|
| [`isabelle/PCIR_Proofs/`](isabelle/PCIR_Proofs) | Session `MIS_Cover`: the PCIR semantics (earlier paper). |
| [`isabelle/PCIR_Quotient/`](isabelle/PCIR_Quotient) | Session `PCIR_Quotient`: the results of this paper (parent `MIS_Cover`). Its README maps each theory to the paper. |
| [`program/`](program) | `atomic_pcir.py`, which produces every number in Section 8 (Python 3.10+, no dependencies). |
| `SHA256SUMS` | Hashes of all files. |

Every result in the paper carries a status marker:
**M** machine-checked in Isabelle/HOL, **P** paper proof only, **V** validated by computation,
**O** implementation obligation, **C** conjecture. Table 7 of the paper lists the status of every
result, and Appendix A gives the Isabelle names.

## Building the proofs

You need Isabelle2025-2.

```bash
cd isabelle && ./build.sh
```

Or, equivalently:

```bash
cd isabelle && isabelle build -d PCIR_Proofs -d PCIR_Quotient PCIR_Quotient
```

Status: both sessions build without errors, with no `sorry`, `oops` or `quick_and_dirty`
(see `isabelle/build_log.txt`).

## Running the experiments

```bash
python3 program/atomic_pcir.py
```

## What is not machine-checked

- The running-time claims (O-notation) of Theorems 5.2, 5.6 and 5.7. Their counts are checked.
- The cited bounds of Christofides and Eppstein.
- The examples showing that (A1) and (A2) are necessary.
- The obligations (A1)–(A3) for a concrete implementation.
- The program and the experiments.

The paper states no conjecture.

## Citation

```bibtex
@unpublished{bouneb-woodcock-atomicpcir,
  author = {Bouneb, Zine El Abidine and Woodcock, Jim},
  title  = {Configuration Quotients and Exact Reductions for Graph Coloring},
  note   = {Draft, version 5},
  year   = {2026}
}
```

## License

MIT License, see [`LICENSE`](LICENSE). Copyright (c) 2026 Zine El Abidine Bouneb and Jim Woodcock.
