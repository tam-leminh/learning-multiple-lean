# Proof notes

[Project overview](../README.md) · [Result register](RESULTS.md) · [Proof dependencies](DEPENDENCIES.md) · [Arithmetic model](UNIFORM.md)

Appendix letters refer to the paper. The [proof register](RESULTS.md) maps the result numbers used in Lean to those in the paper. Unless indicated otherwise, equation numbers in the proof notes and Lean comments follow the first column of the [equation table](EQUATIONS.md).

## Reproducing the check

Follow the [build and replay instructions](../README.md#reproducing-the-check). This directory contains the Lake project.

[GraphClustering.lean](GraphClustering.lean) checks the transitive axiom dependencies of all 7,176 public theorem declarations during the build. It permits only `propext`, `Classical.choice` and `Quot.sound`. The [source check](check_sources.py) compares the 1,381 top-level Lean modules with the Lake roots and import tree, the public theorem names with the audit blocks, and the result links with those declarations. It also counts 969 private theorem and lemma declarations.

[Replay.lean](tools/Replay.lean) reads the compiled modules, including private declarations, and submits the declarations to Lean's kernel in a fresh environment containing only the external dependencies. It rejects project axioms and unfinished proofs. For this revision the kernel replay checked 25,423 declarations, including 17,949 theorem constants. The latter count includes generated proofs. Lean's replay omits 125 unsafe or partial implementation helpers. It skips no theorem declarations. The replay also traces all 17,949 theorem constants through their dependencies, including those in the libraries. It found only the three permitted axioms.

## Verified results

**Lemma 8 in Lean, Lemma 9 in Appendix D.** [restricted_interval_bound](Restricted.lean#L235) restricts the joint measure before taking the observation marginal. Its density hypothesis states that this marginal equals the reference law weighted by the jointly measurable density. This is the definition of the density in (13). Later applications must supply that identity for their sampling laws.

The proof counts at most four eligible intervals and applies Cauchy–Schwarz to counting measure times the reference law. Extended nonnegative integrals cover null events and infinite second moments. [randomized_interval_bound](Randomization.lean) applies the result to a randomized estimator and event using any common Markov kernel for the seed, conditional on the data.

**Lemma 24 in Lean, Lemma 26 in Appendix R.** [loading_bound](Loading.lean#L126) takes two independent random variables with the same law on $[0,\sqrt 2]$ and uses conditional expectations given the first. [loading_condExp](LoadingConditional.lean) reduces them to integrals against the second draw's law. [loading_law_bound](Loading.lean#L84) gives the corresponding bound directly for a probability measure. It retains the signed term $-3\beta^4(q-1)/32$ and includes point masses and both endpoints of each parameter interval.

The proof integrates [power series estimates](LoadingSeries.lean) in [LoadingKernel](LoadingKernel.lean), bounds the [even terms](LoadingEven.lean) and applies a [quadratic log inequality](LoadingLog.lean) to the [odd terms](LoadingOddPoint.lean). The [moment bounds](LoadingMoments.lean) and [square completion](LoadingOdd.lean) avoid dividing by zero variance. [LoadingConstants](LoadingConstants.lean) proves the final polynomial inequalities. The series proof uses geometric bounds on successive terms, giving $5/24$ for the cubic coefficient before relaxing it to $21/100$.

**Lemma 17 in Lean, Lemma 18 in Appendix N.** [degree_fit_all](DegreeFinite.lean#L39) and [degree_lipschitz](DegreeResult.lean#L64) prove (31) and (32). One degree estimator works at all polynomial failure exponents. The graph calculation treats the dependence of the degrees through their shared edges.

**Lemma 18 in Lean, Lemma 19 in Appendix N.** [lemma18_true](Lemma18.lean#L21) and [lemma18_fitted](Lemma18.lean#L38) prove (38) with a single event for all eligible candidates, including those chosen from the observed graph. [lemma18_bounds](Lemma18.lean#L82) gives the normalization, signal, mixed trace and moment bounds. [lemma18_joint](Lemma18.lean#L60) includes the fit error. The [proof notes](STAGE2.md#lemma-18) describe the walk expansion and the generated randomized path algorithms for the [known](UniformTotalPaths.lean#L17) and [fitted](UniformTotalPaths.lean#L47) degree laws, including the posterior draws from the graph.

**Lemma 19 in Lean, Lemma 20 in Appendix O.** [profile_geometry](ProfileResult.lean#L20) proves both Lipschitz bounds for the full profile map and a uniform positive overlap at a common degree law.

**Lemma 22 in Lean, Lemma 23 in Appendix P.** [lemma22](Lemma22.lean#L124) proves the exact mean, the even moments in (57), both signed tails in (58)–(59) and the smoothed total variation bound in (60). The [pairing proof](STAGE2.md#lemma-22) allows repeated noise replicates and singular comparison covariance. [A second proof](Lemma22Sharp.lean#L125) derives the full result from the [sharp diagram bound (70)](CycleDiagram70.lean#L54).

**Proposition 3 (proof in Appendix E).** [proposition3](Proposition3.lean#L54) proves that one observed graph and feature matrix suffice to distinguish any two fixed laws at the recovery boundary with different covariances. [proposition3_band](Proposition3.lean#L83) gives one family of measurable tests whose two error probabilities tend to zero uniformly over every fixed compact subinterval of $(0,\infty)$ for $p/n$. The [proof notes](STAGE2.md#proposition-3) explain why fixed path and cycle cutoffs suffice for existence. [proposition3_growing](Proposition3Growing.lean#L53) verifies the growing cutoffs and conditional variance calculation in Appendix E as well.

**Lemma 20 in Lean, Lemma 21 in Appendix O.** [lemma20](Lemma20.lean#L69) constructs a smooth cube of laws and proves the joint volume estimate (49). The [proof notes](STAGE3.md#lemma-20) describe the explicit quadratic solution for all eight choices of known parameters.

**Lemma 26 in Lean, Lemma 28 in Appendix S.** [lemma26](Lemma26.lean#L60) proves (93)–(95), including the conditional Gaussian law for the noise at each step, the stopped recursion, the energy bound on a deterministic block and the null guarantee without stopping. The [proof notes](STAGE3.md#lemma-26) explain how one scalar process controls the error from projection.

**Corollary 27 in Lean, Corollary 29 in Appendix S.** [corollary27](Corollary27.lean#L114) proves (101) for the short test. The [proof](STAGE3.md#corollary-27) takes the lower limit $n^{-1/3}$ and handles both signs of the alignment.

**Lemma 28 in Lean, Lemma 30 in Appendix T.** [lemma28](Lemma28.lean#L81) proves (103) and (76) in the three-group experiment with the same restriction against every partner. [The proof](STAGE3.md#lemma-28) constructs the angular density explicitly, including its value at any fixed angle after further restrictions.

**Lemma 25 in Lean, Lemma 27 in Appendix R.** [lemma25](Lemma25.lean#L75) proves (76) with a pointwise multiplier for further restrictions. The initial event includes (38) for every eligible pair. [lemma25_recovery](Lemma25.lean#L25) gives the same-law bound for recovery, allowing arbitrarily small class weights and gaps. [The proof](STAGE3.md#lemma-25) uses the reference distribution of paired half-edges, common auxiliary samples and the original Gaussian feature law. [A second proof](Lemma25Original.lean#L39) uses [the empirical restriction and the pressure maximizer](STAGE3.md#original-pressure-argument). [The manuscript proof](STAGE3.md#manuscript-proof-of-lemma-25) uses the binomial mixture and the split angular estimate for [covariance](Lemma25Paper.lean#L43) and [recovery](Lemma25Paper.lean#L24).

**Proposition 29 in Lean, Proposition 31 in Appendix T.** The [graph](Proposition29.lean#L20) and [three-group](Proposition29Three.lean#L66) theorems use one measurable restriction per law. [The proof](STAGE3.md#proposition-29) covers the conditional failure bound, both shell estimates and the finest ball including the additional factor above the boundary.

**Lemma 15 in Lean, Lemma 16 in Appendix J.** [lemma15_graph](Lemma15.lean#L25) and [lemma15_three](IntervalMatrix.lean#L64) give the sum of second moments for all interval partitions and further restrictions. [IntervalRandom](IntervalRandom.lean#L30) includes a common random seed.

**Corollary 23 in Lean, Corollary 24 in Appendix P.** [corollary23_rate](Corollary23Rate.lean#L18) couples both score vectors to the same Gaussian vector with the error in (69). [corollary23_path](Corollary23.lean#L52) identifies the joint law of the sums with Brownian motion at the times in (68). The [proof](STAGE3.md#corollary-23) includes (67).

**Lemma 9 in Lean, Lemma 10 in Appendix J.** [lemma9_graph](Lemma9.lean#L22) and [lemma9_three](Lemma9Three.lean#L19) prove (14) and the exclusion probability. The [proof](STAGE3.md#lemma-9) gives one event for all partitions and chooses the constant limiting the excess before the tolerance.

**Lemma 10 in Lean, Lemma 11 in Appendix F.** [lemma10](Lemma10.lean#L27) proves the arcsine probability for every interior split of a Brownian path and the continuity of the distribution of the difference of the maxima. The [proof](STAGE4.md#lemma-10) derives reflection on grids and evaluates the Gaussian sector probability.

**Lemma 21 in Lean, Lemma 22 in Appendix O.** [lemma21](UniformTotalLists.lean#L28) constructs the lists from the first graph's degrees and supplied parameters. The [proof](STAGE4.md#lemma-21) checks the full profile distance, both cutoffs and an arithmetic implementation.

**Lemma 7 in Lean, Lemma 8 in Appendix I.** [lemma7_i](GraphEstimate.lean#L68) and [lemma7_ii](MatrixSearchUpper.lean#L69) prove the upper arcsine bounds in both models. [The graph estimator](STAGE4.md#lemma-7) needs neither the recovery level nor the tolerance exponent.

**Theorem 2 (proof in Appendix D).** [theorem2](Theorem2.lean#L24) proves that $2d$ networks suffice and a single prior rules out every smaller number, including zero. The [two conclusions](STAGE4.md#theorem-2i) use the same observed data.

**Lemma 11 in Lean, Lemma 12 in Appendix J.** [lemma11](Lemma11.lean#L22) bounds joint success on the early residual event for all randomized estimators, uniformly over the aspect band. The [proof notes](STAGE5.md#lemma-11) distinguish the latent event from the observable test.

**Lemma 16 in Lean, Lemma 17 in Appendix K.** [The Gaussian comparison](Lemma16First.lean#L17) and [Brownian survival bound](Lemma16Second.lean#L24) hold uniformly as specified in the lemma.

**Lemma 31 in Lean, Lemma 25 in Appendix Q.** The [uniform proof](UniformLemma31.lean#L63) generates the score program from the three sizes. The original [lemma31](Lemma31.lean#L57) verifies exact score evaluation in the [arithmetic circuit model](STAGE5.md#lemma-31) with fixed real literals.

**Proposition 6 (proof in Appendix H).** [proposition6](MatrixSearchEstimator.lean#L129) proves the minimum is two matrices with known strength and four with unknown strength. The [proof](STAGE4.md#proposition-6) uses a single estimator at all tolerances and includes randomized estimators in the lower bound.

## Estimates for growing cutoffs

[Stage 2](STAGE2.md#estimates-for-the-main-theorems) includes the comparison of candidates with a shared pure-noise prefix at the critical network count. The [walk estimates](PathWalkMoments.lean#L67) supply the five mean bounds and all deletion moments used for (38). The [comparison over all lists](CycleScaleVerified.lean#L27) uses the coordinate and aspect ratio bounds of Lemma 22. The [graph search](STAGE4.md#lemma-7) supplies the list sizes and conditional inputs.

## Supporting results for the minimum count

At the community recovery boundary $\lambda=1$, let $m$ be the number of independent networks, each with $n$ vertices. The target is the covariance between the edge propensity and the squared feature loading $b$. Let $\ell\ge2$ be the number of propensity values and let $u$ count how many of the graph interaction, the feature strength and $\mathbb E[\sqrt b]$ are unknown. For $d\coloneqq 2\ell-3+u$, Theorem 2 gives $2d$ as the minimum fixed number of networks for uniformly consistent covariance estimation. The initial argument treats $m$ and $d$ as natural numbers. [Lemma 20](Lemma20.lean#L69) realizes this dimension. [Lemma 21](Lemma21.lean#L18) proves the matching covering bound.

| Result in the paper | Checked result | Full result |
|---|---|---|
| Appendix D, Lemma 9, (19) | [Intervals](Intervals.lean) gives a stronger constant for a bounded target with square integrable bin densities and a partition starting at zero. | The full statement is verified in [Restricted](Restricted.lean). |
| Appendix J, proof of Lemma 16 | [Pairs](Pairs.lean) uses Tonelli's theorem to integrate the product of two likelihoods at the same observation over independent prior draws in a common bin. A finite bound on the sum of these integrals supplies the second moments required above. | [Lemma 15](STAGE3.md#lemma-15) proves the integrated bound using the prior in Lemma 20 and Proposition 29. [Lemma 9](STAGE3.md#lemma-9) gives the joint construction. |
| Appendix J, Lemma 10, Step 2 | [Horizon](Horizon.lean), [Shells](Shells.lean), [Innermost](Innermost.lean) and [Boundary](Boundary.lean) prove that the right side of (18) tends to zero at $\lambda=1$ for $m<2d$. This includes the floor in (11), the harmonic sums in (68) and every positive tolerance sequence tending to zero. | [FewLast](FewLast.lean#L69) proves convergence in both models and allows levels above one. |
| Theorem 2(ii) | [Necessity](Necessity.lean) and [Boundary](Boundary.lean) take the supremum over measurable estimators at each sample size. Under the restriction and moment estimates, the prior probability of success tends to zero uniformly over those estimators. | [theorem2_ii](InferenceNecessity.lean#L57) proves the full lower bound and the almost-everywhere consequence. |
| Theorem 2(i) | [Sufficiency](Sufficiency.lean) derives uniform consistency at each fixed tolerance from (12) for a common estimator. | [theorem2_i](Theorem2.lean#L17) proves this for the observed experiment, including extra networks. |
| Appendix O, Lemma 20, (56) | [Profile](Profile.lean) proves the moment inequality and sums the series over path lengths, including opposite interaction signs. | The full statement is now verified in [ProfileResult](ProfileResult.lean). |

The declaration **necessity_of_equation18** starts from a full observation density. [Lemma 9](STAGE3.md#lemma-9) instead gives a measurable event in the joint sampling law and an unnormalized density for its observation marginal. This form fits the full statement of Lemma 8.

For (13), [Intervals](Intervals.lean) partitions the line into $[i\epsilon,(i+1)\epsilon)$ for integers $i$ and tolerance $\epsilon>0$. If the error is at most $\epsilon$, the two bin indices differ by at most one. This proves (13) with **3 in place of 4** under the square root. The paper's bound remains valid.

## A shorter route for the lower bound

For $m<2d$, set $\zeta\coloneqq(d-m/2)/4$ and choose $h>0$ with $hm\le\zeta$. At scale $j$, write $s_j\coloneqq j\log 2$ and let $t_j$ be the Gaussian comparison variance in (68). Lean proves $t_j\le m s_j$.

In Step 1 of Lemma 9, condition only on the initially retained variables. For the pure noise score $N_j$ in (104), apply (59) to $hN_j$ with variance bound $1+h^2t_j$. Use the same maximum order at every scale and set the coefficients of orders above $4^j$ to zero. For a fixed intercept $L\ge1$, the threshold $h(L+\zeta s_j)$ is at most $(1+h\zeta/6)\log n$ for all sufficiently large $n$ because $s_j\le(\log n)/6$. This choice keeps the tail constant $C$ independent of $L$.

Given these per-scale bounds, [Exclusion](Exclusion.lean) proves for the last scale $J$ that

$$
\Pr\{\exists j\in\{1,\ldots,J\},\ N_j>L+\zeta s_j\}
\le \frac{C\exp(1/2-hL)}{1-\exp(-h\zeta\log(2)/2)}.
$$

The right side tends to zero as $L$ increases. This avoids the Brownian coupling for this step. [FewTail](FewTail.lean#L46) proves the tail estimates and the upper bound on the last scale. [Proposition 29](STAGE3.md#proposition-29) bounds the two other exclusions. [FewMiss](FewMiss.lean#L76) combines the three exclusions. This argument requires $\zeta>0$, so it cannot give the arcsine law at $m=2d$.

## Theorems 4 and 5 and community recovery

[Theorem 4(i)](UniformTotalFour.lean#L43) proves the minimax limit and gives a finite-bit estimator attaining it. The [generated procedure](UniformTotalFour.lean#L25) satisfies the [upper bound throughout the window](UniformWindow.lean#L20). [Lemma 12](STAGE5.md#lemma-12) proves the shorter search bounds and the integrated prior lower bound. [Theorem 4(ii)](Theorem4Rates.lean#L17) gives matching upper and lower rates for the error probability and mean squared error. [Stage 6](STAGE6.md) proves Lemmas 13 and 14 and all three parts of Theorem 5. [Lemma 30](STAGE6.md#lemma-30) gives the singular vector bound. [Proposition 1](STAGE6.md#proposition-1) establishes the threshold for community recovery.
