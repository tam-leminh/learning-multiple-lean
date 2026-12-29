# Proof dependencies of the 31 results in the paper

This table follows the Lean declarations used by each proof. The [register](RESULTS.md) gives the mathematical prerequisites and links to the statements. The **Lean** and **Paper** columns distinguish the numbering in the formalization from that in the manuscript.

## Where the full estimates enter

The [growing-cutoff proof of Proposition 3](Proposition3Growing.lean#L53) needs a second moment. The [variance calculation](PairGrowingVariance.lean#L17) specializes [Estimate.moments](CycleDiagMoments.lean#L53) to order two and uses the [exact second moment](CycleMeanJoint.lean#L78). It can therefore use the pairing argument from Lemma 22 without invoking [lemma22](Lemma22.lean#L124) itself. The table includes 22 for Proposition 3 because it uses [the pairing estimate](CycleDiagResidual.lean#L23) linked on that row.

[Theorem 4(ii)](Theorem4Rates.lean#L17) reaches [lemma22](Lemma22.lean#L124) through [Lemma 12(ii)](Lemma12Second.lean#L19) and the [coupling in Corollary 23](Corollary23Rate.lean#L18). The lower bound for [Theorem 4(i)](Theorem4First.lean#L21) uses [lemma22_uniform](Lemma22.lean#L58) in the [calculation for the early event](EarlyRare.lean#L29).

## Reading the table

Each row starts with all named theorem links in the corresponding register entry, including alternative proofs. **Public proofs** counts distinct public theorem and lemma declarations reached, including the starting declarations. **Theorem constants** also includes private and compiler-generated proofs. Both counts concern this project. The union counts shared proofs just once. The full build and replay also check declarations beyond that union, including earlier versions of the arguments.

**Other Lean results reached** lists the other rows for which at least one linked declaration occurs anywhere in the dependency chain. A proof may use just one clause of a cited result, or a supporting estimate that the register does not name. A missing number therefore says nothing about the use of shared intermediate estimates. The table records the present formal proofs and makes no claim of logical necessity.

| Lean | Paper | Linked proofs | Public proofs | Theorem constants | Other Lean results reached |
|---|---|---:|---:|---:|---|
| Proposition 1 | 1 | 3 | 1,616 | 3,249 | 18, 25 |
| Theorem 2 | 2 | 4 | 3,215 | 6,467 | 7, 8, 9, 10, 15, 18, 19, 20, 22, 23, 25, 26, 27, 29 |
| Proposition 3 | 3 | 3 | 1,117 | 2,783 | 18, 22 |
| Theorem 4 | 4 | 5 | 4,680 | 9,295 | 7, 8, 9, 10, 11, 12, 16, 18, 19, 20, 22, 23, 25, 26, 27, 29, 31 |
| Theorem 5 | 5 | 6 | 4,366 | 8,709 | 7, 8, 9, 10, 13, 14, 15, 18, 19, 20, 22, 23, 25, 26, 27, 29 |
| Proposition 6 | 6 | 2 | 1,742 | 3,350 | 7, 8, 9, 10, 15, 22, 23, 26, 27, 28, 29 |
| Lemma 7 | 8 | 4 | 2,934 | 6,269 | 10, 19, 22, 23, 31 |
| Lemma 8 | 9 | 1 | 1 | 15 | — |
| Lemma 9 | 10 | 3 | 2,494 | 5,094 | 15, 18, 22, 25, 26, 27, 28, 29 |
| Lemma 10 | 11 | 1 | 62 | 86 | — |
| Lemma 11 | 12 | 2 | 2,731 | 5,522 | 8, 9, 10, 18, 22, 23, 25, 26, 27, 29 |
| Lemma 12 | 13 | 2 | 3,207 | 6,433 | 8, 9, 16, 18, 19, 22, 23, 25, 26, 27, 29 |
| Lemma 13 | 14 | 1 | 392 | 806 | 19, 20 |
| Lemma 14 | 15 | 3 | 2,018 | 4,436 | 19, 26 |
| Lemma 15 | 16 | 3 | 2,387 | 4,933 | 18, 22, 25, 26, 27, 28, 29 |
| Lemma 16 | 17 | 2 | 85 | 117 | — |
| Lemma 17 | 18 | 2 | 29 | 152 | — |
| Lemma 18 | 19 | 11 | 1,204 | 2,829 | — |
| Lemma 19 | 20 | 1 | 66 | 187 | — |
| Lemma 20 | 21 | 3 | 158 | 354 | 19 |
| Lemma 21 | 22 | 4 | 598 | 1,354 | 19 |
| Lemma 22 | 23 | 3 | 446 | 1,030 | — |
| Corollary 23 | 24 | 2 | 528 | 1,167 | 22 |
| Lemma 24 | 26 | 2 | 17 | 39 | — |
| Lemma 25 | 27 | 4 | 1,207 | 2,484 | 18 |
| Lemma 26 | 28 | 2 | 315 | 630 | — |
| Corollary 27 | 29 | 2 | 349 | 706 | 26 |
| Lemma 28 | 30 | 2 | 165 | 296 | — |
| Proposition 29 | 31 | 2 | 2,316 | 4,765 | 18, 22, 25, 26, 27, 28 |
| Lemma 30 | 7 | 2 | 303 | 583 | — |
| Lemma 31 | 25 | 2 | 368 | 737 | — |
| **Union** | | 89 | 6,319 | 12,360 | |

## Reproducing a trace

Follow the [build instructions](README.md#reproducing-the-check). The [kernel replay](tools/Replay.lean) with `--dependencies` writes the local dependency edges to `.lake/proof-edges.jsonl`. The [checker](check_dependencies.py) follows references in types, bodies and inductive declarations through private definitions and proofs. The axiom check also follows external declarations.

    python check_dependencies.py
    python check_dependencies.py --lean 3 --to Estimate.moments
    python check_dependencies.py --lean 3 --to Cycle.lemma22
    python check_dependencies.py --lean 4 --to Cycle.lemma22
    python check_dependencies.py --lean 4 --to Cycle.lemma22_uniform

Supply a full declaration name or a unique suffix. Each query gives one shortest path or reports that no path exists. Use `--lean 3` to see the starting proofs and `--lean 3 --list` to see all the public proofs they reach. The Python check reads the last dependency export. Rerun the build and replay after any Lean change.
