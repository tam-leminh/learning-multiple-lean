# Stage 5 of the verification

## Lemma 16

[lemma16_first](Lemma16First.lean#L17) compares lower rectangles for two finite centered Gaussian vectors with the same coordinate variances and ordered cross moments. The vectors can live on different probability spaces. The proof rotates two independent Gaussian vectors, uses scalar Gaussian regression for the derivative and approximates each closed half-line by smooth nonincreasing cutoffs. The cutoffs converge to one at the endpoint. The result includes singular covariance matrices and coordinates of variance zero.

[lemma16_second](Lemma16Second.lean#L24) bounds the probability of staying below $b+A i^{1/4}$ for the first $l$ observations by $K(1+b)/\sqrt l$. The same $K$ works for every $b\ge0$, process, length and grid with gaps in $[c,C]$. The proof only uses the finite-dimensional laws of the Brownian motion. It bounds the accumulated overshoot by a fourth-root buffer and a summable sixth-moment remainder. [Splitting at the halfway index](BrownianBelowHalf.lean) gives a recursion for the survival probability and the expected distance to the boundary on survival. [The recursion](BrownianBelowRecursion.lean) gives the uniform constant.

## Lemma 31

[lemma31](Lemma31.lean#L57) proves that for each $n,p,M$ one straight-line program takes only the entries of a real symmetric $H$ and a real matrix $Y$. It outputs $C_1$ through $C_M$ using one shared square root of $np$ and at most $(2(n+p+M)+10)^{42}$ binary field operations. The [gate model](CycleDAG.lean#L20) requires nonzero divisors on the input domain. It counts real arithmetic, with fixed real literals available to the program.

The [formal series argument](CycleComputeSeries.lean) and the [contraction identity](CycleComputeContraction.lean) preserve the Hermite multiplicities of repeated entries. The [numerator and reciprocal tables](CycleComputeTables.lean) use interpolation in a fixed number of variables. The proof works directly for singular and indefinite $H$. [cycles_from_entries](Lemma31.lean#L22) allows the entries of both matrices to come from a preceding computation.

The [uniform generator](UNIFORM.md#cycle-scores) gives a separate bound. The original result is an arithmetic size bound for each input shape. The proof permits coefficients that depend on the shape and the cutoff. In particular [ridge_decomp](CycleComputeRidge.lean) obtains table coefficients by a spanning argument. The bound does not charge for generating the circuit or these literals from the dimensions.

## Lemma 11

[lemma11](Lemma11.lean#L22) uses a fixed cube and rescales only the feature strength. The limit is uniform in the aspect band and in estimators with a data-dependent random seed. Even the auxiliary types may be observed. [early_eq](EarlyJoint.lean#L31) identifies the target with the first cube coordinate almost everywhere and eliminates the auxiliary restrictions from the probability in the statement.

The maximum before the split must strictly exceed the later maximum by the stated positive margin. This event depends on the residual noise. The [observable test](EarlyRare.lean) scans a deterministic grid inside the prior cube. The count of grid points cancels the exponential factor in the upper score tail under the reference law at $m=2d$. The [coupled score comparison](EarlyMatch.lean) uses the same Gaussian arrays for the nearby profile and the residual. The [detection step](EarlyDetects.lean) handles all retained scales simultaneously. [joint_bound](EarlyLimit.lean#L19) combines the interval and price bounds with the mass of the early event.

## Lemma 12

[rule_bound](ShortSearchRule.lean#L52) and [lemma12_first](Lemma12First.lean#L17) prove part (i) for the shorter search, including the empty-list convention. The covariance and profile reports use the same observations and seed. A single constant controls the exceptional probability, the covariance comparison and the profile tail for every radius in $(0,1]$.

For part (ii), [paired_survival_clock](PairedSurvival.lean#L55) bounds the conditional probability that two translated residual paths satisfy both barriers. The comparison uses a common Gaussian offset and two independent branches. It includes separation at scale zero. The price includes the simultaneous coupling error.

[lemma12_second](Lemma12Second.lean#L19) fixes one tolerance before choosing the dimensions or the estimator. [The retained event](RiskRetained.lean#L217) has probability at least $c/\sqrt T$. [The overlap estimate](RiskOverlap.lean) also handles parameters separated at the initial scale. [The restricted family](RiskFamily.lean#L33) uses the two-path estimate at the early scales and the ordinary barrier estimate later. [The interval sum](RiskIntervals.lean#L46) costs at most $\gamma/T$ for any fixed $\gamma>0$ after the tolerance is chosen sufficiently small. [The prior comparison](RiskPrior.lean#L35) turns this into a loss of at most $c/(2\sqrt T)$ and passes to the original data, including randomized estimators.

## Theorem 4

[theorem4_curve](Theorem4Curve.lean#L18) proves the minimax equality and gives one rule attaining the limit for every exponent, admissible sequence of levels and sequence of aspect ratios. [The lower bound](ArcLower.lean) lets the residual margin and the loss allowance tend to zero together. [The prior reduction](ArcPrior.lean) fixes all supplied parameters and projects the estimator back to the observations in the model.

[The Bayes limit](ArcBayes.lean#L99) gives the same curve for the cube prior.

The uniform [theorem4_first](UniformTheorem4.lean#L20) binds the risk and the cost to the same estimator. The [joint result](UniformDesignTheorem4.lean#L24) also gives the entire window bound with the same [finite set of inputs](UNIFORM.md#finite-design-inputs). The [posterior draw](GraphBitPosterior.lean#L188) uses $b\coloneqq\lceil\log_2(n^3+1)\rceil$ independent fair bits per vertex and $mnb$ bits in total. The probability penalty is at most $mn\ell/2^b\le m\ell/n^2$ for $n>0$. [The color approximation](GraphRandomColors.lean#L50) costs at most $m/n$ for exceptional graphs and another $m/n$ conditional on the other graphs. The order of integration matters. [The averaging argument](GraphRandomRule.lean) fixes the color bits while transferring the posterior law, then averages over the bits after conditioning on the fitted observations. [The risk bound](GraphRandomRisk.lean#L46) uses the same normalization guards and first maximizing candidate as the program.

[The generated program](UniformFour.lean#L101) recovers the walk cutoff and repetition count, fits the first graph, constructs the ordered lists and computes the scores. The bound $A(n+p+1)^d$ holds for all sufficiently large $n$, every $p$, every supplied value, every graph and feature matrix and every seed. The constants $A$ and $d$ are chosen before the dimensions. [Theorem 4(i) for every size](UniformTotalFour.lean#L43) includes the initial size comparison and preserves both the window bound and the limit. [The search proof](UniformPacket.lean) covers failed normalizations and ties. [The cost model](UNIFORM.md#cost-model) includes real comparisons, square roots and both kinds of random bits.

The [earlier proof](Theorem4First.lean#L21) permits size-specific programs and [posterior tables](GraphBitLookup.lean). In the uniform proof, the [posterior calculation](UniformDraw.lean) and [cycle computation](UniformLemma31.lean) generate their coefficients and reproduce the same values from fixed design inputs.

For part (ii), [mse_upper](BoundaryRateUpper.lean#L79) integrates the profile tail and uses clipping on the exceptional set. [tail_upper](BoundaryRateUpper.lean#L90) follows for fixed positive tolerances. [theorem4_ii](Theorem4Rates.lean#L17) applies [matching_of_lower](BoundaryRate.lean#L37) to Lemma 12(ii). At one fixed positive tolerance the minimax error probability and the minimax mean squared error both have order $1/\sqrt{\log n}$.
