# Proof map for the 31 numbered results

The [proof register](RESULTS.md) links each result in the paper to its Lean declarations. Appendix letters refer to the paper. Result and equation numbers follow the Lean declarations and proof notes unless the table identifies them as references to the paper. The **Paper** column of the register gives the corresponding numbers in the manuscript. The [dependency table](DEPENDENCIES.md) traces the proofs checked by Lean.

## Structure of the proofs

| Section | Lean numbers | Subject |
|---|---|---|
| 1 | 8, 24 | Restricted probabilities and loading moments |
| 2 | 17, 19, 18, 22, 3 | Testing two specified laws |
| 3 | 20, 26, 27, 28, 25, 29, 15, 23, 9 | Lower bounds below the minimum number of networks or matrices |
| 4 | 10, 21, 7, 2, 6 | Minimum numbers of networks and matrices |
| 5 | 16, 11, 12, 31, 4 | Estimation error at the boundary and computational guarantees |
| 6 | 13, 14, 5, 30, 1 | Other recovery regimes and community recovery |

## Intermediate results

For **Lemma 8**, [Restricted](Restricted.lean) uses counting measure on the intervals and extended nonnegative integrals. This gives the full result without the finite second moment hypotheses in [Intervals](Intervals.lean). [Randomization](Randomization.lean) handles an observation-dependent seed. For **Lemma 24**, [Loading](Loading.lean) proves the inequality both under the common law and in terms of conditional expectations. Lemma 25 uses the common-law version.

For **Proposition 3**, the [first proof](STAGE2.md#proposition-3) chooses a finite test for each desired error and uses diagonal selection. The [second proof](Proposition3Growing.lean#L53) uses the growing cutoffs in the manuscript. The [walk expansion](STAGE2.md#lemma-18) proves (38) at growing cutoffs. The [cycle score bounds](STAGE2.md#lemma-22) cover growing cutoffs, both tails and Gaussian comparison after smoothing. [The cube](STAGE3.md#lemma-20) supplies the first prior in Section 3 of the register. 

| Source in the paper | Lean proof | Application |
|---|---|---|
| Appendix R, (86) | [The Gaussian identity](GaussianShift.lean#L91) holds for every nonnegative measurable test. [The three-group marginal](ThreeMarginal.lean#L69) includes arbitrary additional restrictions. | The [graph marginal](LikelihoodReference.lean#L87) and [product identity](LikelihoodReference.lean#L75) complete this step for both models. |
| Appendix N, implementation | [Lemma18Bits](Lemma18Bits.lean) covers the graph inputs, random bits, polynomial cost and the four estimates after normalization. | The randomized evaluation claim following (38) supports the later computational results. |
| Appendix P, (75) | [Lemma 22](Lemma22.lean#L124) couples the score coordinates to the Gaussian vector. | [Corollary 23](STAGE3.md#corollary-23) identifies the full joint law of the prefix sums. |
| Appendix S, (106) | [Verified](ProbeExposure.lean#L88) by induction on the projected products revealed through the current step. | Lemma 26 supports both the short test in Corollary 27 and the longer search in Lemma 14. |

The [Brownian comparison](STAGE4.md#lemma-10) uses reflection on finite grids. The [spectral estimates](STAGE6.md#lemma-30) use Gaussian comparison and a resolvent argument. Both proofs are included in the project.

## Main results

* **Lower bound.** [Proposition 29](STAGE3.md#proposition-29) combines 25 or 28 with 22 and 27. It chooses each restriction before seeing the other law and proves (106) for nearby profiles separately. [Lemma 15](STAGE3.md#lemma-15) uses the two prior volume bounds. [Lemma 9](STAGE3.md#lemma-9) supplies the restrictions in both models. [Theorem 2(ii)](STAGE4.md#theorem-2ii) applies Lemma 8 with one prior from 20 before quantifying over shrinking tolerances and estimators, including the common marginal and almost-everywhere consequences. [Exclusion](Exclusion.lean) offers a shorter route via (59) below $2d$. [Corollary 23](STAGE3.md#corollary-23) also proves the coupling used in the manuscript.
* **Upper bound.** [Lemma 7](STAGE4.md#lemma-7) applies the search to the observed data. [Lemma 11](STAGE5.md#lemma-11) gives the matching shrinking-tolerance lower bound. [Lemma 12](STAGE5.md#lemma-12) supplies the estimates at fixed tolerance, including the two-path lower bound. [Theorem 4(ii)](Theorem4Rates.lean#L17) combines them.
* **Computation and recovery.** [Theorem 4(i)](UniformTotalFour.lean#L43) combines 31 with path sampling, list construction and Appendix I, Step 3. [Theorem 5(iii)](UniformTotalTheorem5.lean#L22) uses the distinct grid, random starts, noise reuse, Gaussian draws and separation bound in [Lemma 14](STAGE6.md#lemma-14). [Proposition 1](STAGE6.md#proposition-1) uses the known-law path calculation, [Lemma 30](STAGE6.md#lemma-30) and the same-law angle bound.
