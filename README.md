# Learning from multiple networks at the community recovery boundary - Lean verification

This repository contains the Lean 4 formalization of all 31 numbered results in the paper *Learning from multiple networks at the community recovery boundary*. The [proof register](lean/RESULTS.md) links each result to its Lean statements, including intermediate estimates and alternative derivations.

## Main results

| Paper | Lean statements |
| --- | --- |
| Proposition 1 · Community recovery | [Impossibility](lean/Proposition1First.lean#L48) · [Recovery](lean/Proposition1Second.lean#L32) |
| Theorem 2 · Minimum number of networks | [Both directions](lean/Theorem2.lean#L24) |
| Proposition 3 · Testing two specified laws | [Uniform test](lean/Proposition3.lean#L54) · [Growing cutoffs](lean/Proposition3Growing.lean#L53) |
| Theorem 4 · Estimation error at the boundary | [Minimax limit and algorithm](lean/UniformTotalFour.lean#L43) · [Rates](lean/Theorem4Rates.lean#L17) |
| Theorem 5 · Other recovery regimes | [Risk](lean/Theorem5First.lean#L17) · [Network count](lean/Theorem5Second.lean#L19) · [One-network estimator](lean/UniformTotalTheorem5.lean#L22) |
| Proposition 6 · Three-group model | [Minimum number of matrices](lean/MatrixSearchEstimator.lean#L129) |

Use the **Paper** column in the [register](lean/RESULTS.md) to look up a result by its number in the paper. The **Lean** column gives the numbers used in the formalization and proof notes. For example, [Lemma 25 in the paper](lean/UniformLemma31.lean#L63) is named `lemma31`. The [equation table](lean/EQUATIONS.md) maps the appendix equations by label.

## Reproducing the check

The [Lean toolchain](lean/lean-toolchain) selects Lean 4.37.1. The [Lake manifest](lean/lake-manifest.json) pins mathlib and its dependencies. Install Lean through elan and make sure Git is available. From the directory containing this README, run

```sh
cd lean
lake exe cache get
lake build
```

The first run downloads dependencies. Set `LEAN_NUM_THREADS=1` before the build to limit it to one worker. The [project entry point](lean/GraphClustering.lean) checks the axiom dependencies of the public theorems during the build.

For a separate kernel replay and a record of the proof dependencies, continue in `lean/` with

```sh
lake env lean -j1 --run tools/Replay.lean --dependencies
```

The replay writes `.lake/proof-edges.jsonl`. The following optional checks use Python 3.9 or later and its standard library.

```sh
python check_sources.py
python check_dependencies.py
python check_original.py
python check_uniform.py
```

These commands check the source inventory, the [dependency table](lean/DEPENDENCIES.md), the proof routes corresponding to the paper and the [arithmetic programs](lean/UNIFORM.md). On Windows, `.\check.ps1 -Replay` runs both the build and replay from the project directory.

## Scope

The [arithmetic bounds](lean/UNIFORM.md#cost-model) count exact real arithmetic, comparisons, square roots and random bits. Theorem 5(iii) also counts scalar standard Gaussian draws. For each fixed model class and number of types, the cost bound holds for every pair of dimensions, input and seed. The proofs use fixed design constants and give no bound on bit complexity or elapsed time.

Lean checks the formal statements and their proofs. Comparing those statements with the paper requires mathematical judgment. The [proof notes](lean/README.md) explain the alternative constructions used for some results. The [proof map](lean/PLAN.md) groups the proofs by subject.
