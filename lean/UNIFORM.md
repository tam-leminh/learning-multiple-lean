# Uniform arithmetic programs

For each fixed class and number $\ell$ of propensity types, Lean verifies a single construction for each estimator. Let $n$ be the number of vertices and let $p$ be the feature dimension. For every $n,p$ the cost on **every** input and seed is at most $A(n+p+1)^d$ for constants $A,d$ independent of $n$ and $p$. The statistical bounds concern those same estimators.

| Paper result | Lean statement | What the generated code computes |
|---|---|---|
| Theorem 4(i) | [theorem4_first](UniformTotalFour.lean#L43) | The estimator attaining the sharp minimax limit |
| Theorem 5(iii) | [theorem5_iii](UniformTotalTheorem5.lean#L22) | The one-network estimator above the recovery window |
| Lemma 8(i) | [lemma7_i](UniformWindow.lean#L20) | The finite-bit search throughout the two-sided window |
| Lemma 15 | [lemma14](UniformTotalTrial.lean#L82) | Both the first accepted trial and its reported covariance |
| Lemma 19 | [lemma18_known](UniformTotalPaths.lean#L17) and [lemma18_fitted](UniformTotalPaths.lean#L47) | The randomized path matrix under the known and fitted degree laws |
| Lemma 22 | [lemma21](UniformTotalLists.lean#L28) | The lists of parameters and their fitted covariances |
| Lemma 25 | [lemma31](UniformLemma31.lean#L63) | All cycle scores through the requested order |

The [register](RESULTS.md) also lists the earlier proofs that allow a program and real literals for each size. The table above links to the uniform proofs. The **Lean** column of the register gives the numbers used in the formalization.

## Cost model

We count exact real arithmetic, comparisons, square roots and the random bits specified by each procedure. The one-network procedure also uses independent standard Gaussian coordinates at unit cost. An instruction can store a result and read it in later steps. The bounds include the stated table operations and can charge more than the work on an individual branch.

The [replicated](UniformFour.lean) and [single-network](UniformFive.lean) generators take natural sizes and fixed design choices. A finite [comparison scan](UniformColorsCutoff.lean) calculates the walk cutoff from $n$ and a fixed upper bound in $(0,1)$. The [setup proof](UniformLayout.lean) identifies its integer output with the cutoff in the probability argument. The proof named `Ready` in the statements certifies this equality and the repetition count. It supplies no instructions or real values. The second stage uses the computed integer to index its tables.

The arithmetic model allows a finite set of real design constants chosen before the dimensions. They include the class bounds, search and probe constants, $\log 2$ and the single exponential described below. Exact real evaluation is a mathematical function in Lean. The generators themselves use computable definitions. The bounds exclude host-side code generation, integer enumeration and indexing, memory management, bit complexity and simulation of Gaussian draws from bits. They give no bound on Lean's running time or floating-point errors.

## Finite design inputs

The class in [Classes](InferenceClass.lean#L19) may have an arbitrary compact support and two irregular endpoint functions. Neither estimator needs to test membership in that support or evaluate the endpoints. The [common design](UniformDesign.lean#L20) consists of a positive integer and five real registers. They hold the grid scale, the two mixture bounds, the two interaction bounds and the base for computing the fitted exponentials. Each search also has a fixed finite set of tuning parameters.

The [replicated evaluator](UniformDesignFour.lean#L54) takes the class registers, the subcritical bound, the list radius and separation, the repetition exponent, the available side information, the data and the seed. The [one-network evaluator](UniformDesignFive.lean#L72) uses the class registers, the bounds and probe constants, the threshold parameter, the repetition exponent, the data and the seed. The common walk cutoff bound enters when building the two programs. The [list evaluator](UniformDesignDegrees.lean) uses the observed degrees. Lean proves equality of the outputs, safety conditions and charges with the programs used in the statistical proofs. This includes the [stored path calculation](UniformDesignRaw.lean).

## Every sample size

The [replicated](UniformDesignTheorem4.lean#L24) and [single-network](UniformDesignTheorem5.lean#L24) analyses first give a fixed design and an arithmetic bound for sufficiently large $n$. Choose a positive integer $N$ beyond which the guarantees hold. Its existence is proved in Lean. The proof supplies no practical numerical estimate of $N$. The programs [compare](UniformTotal.lean#L35) $n$ with $N$ before generating the tables. For $n<N$, both estimators return zero with a deterministic seed, and the search reports no selected index. Otherwise they run the original design. If the bound on that design is $A(n+p+1)^d$, the [bound including the comparison](UniformTotal.lean#L47) is $(2N+11+A)(n+p+1)^{d+1}$ at every size.

Changing an initial segment preserves the window bound and the minimax limit in [Theorem 4(i)](UniformTotalFour.lean#L43). For [Theorem 5(iii)](UniformTotalTheorem5.lean#L22), fix one sufficiently large calibration $u$. The admissible levels for any $c_2\ge u$ are a subset of those for $u$. The same estimator, cost polynomial and statistical constant work for all such $c_2$. Increasing the error constant by $N^2$ gives the [success bound](UniformTotalAccuracy.lean#L43) at every positive $n$ for which the graph model is defined. For the [risk bound](UniformTotalInitial.lean#L54), at $n=1$ there are no possible edges. For $2\le n<N$, the enlarged tolerance covers the whole covariance range.

The cost proof is deterministic and covers every input. The probability assertions concern the graph experiment. At small sizes the formula for an edge probability can exceed one. Both theorem statements include [ProbabilityLaws](UniformTotalModel.lean#L59). Lean proves that the observation and seed law has total mass one whenever all conditional edge probabilities are in $[0,1]$. The [uniform sufficient condition](UniformTotalModel.lean) is $n\ge 2R^2/\delta$. No change to the graph model is needed.

The [list procedure](UniformTotalLists.lean#L28) returns no entries below its own cutoff. The two [path procedures](UniformTotalPaths.lean) return zero matrices on their initial segments. Their operation bounds include the $n^2$ writes and assembly from the supplied endpoint values. Their statistical estimates retain the original asymptotic quantifiers. The cycle program covers every size directly.

## Estimator inputs

For $n>0$, the [degree fit](UniformFit.lean) uses all $n$ vertices. Its grid resolution $q$ is the smallest power of two at least $n$, so $n\le q<2n$. For class bounds $\delta,R$, let $s$ denote the fixed positive integer [scale](NetFitGrid.lean#L21). For a grid rate $y$, the [fit objective](UniformGridPoint.lean#L46) approximates $\exp(-y)$ by $(1-y/(s q))^{s q}$. In the posterior calculation, every fitted rate is a multiple of $1/(s q)$. Successive square roots of the fixed constant $\exp(-1/s)$ and integer powers give the exact fitted exponentials. The proof takes that base as a design constant.

The manuscript uses a different grid and approximates the posterior exponentials. The [proof of the fit error bound](UniformFitJoint.lean) and the [arithmetic preprocessing proof](UniformPre.lean) in Lean apply to the same dyadic fit. Both statistical theorems use it.

[The posterior program](UniformDraw.lean#L78) reproduces the inputs of the earlier posterior tables on every Boolean graph and every seed. For the main estimators, the [binary encoding](UniformBinary.lean) uses $\lceil\log_2(n^3+1)\rceil$ fair bits per vertex with the least significant bit first. The coloring words are separate. The [path recurrence](UniformPathDPProgram.lean) stores a table indexed by a color subset and two vertices. The [work bound](UniformRaw.lean) uses the polynomial bound on the number of subsets. The [stored evaluations](UniformRawCacheExec.lean) agree with the path program and include a bound on the additional writes. Normalization is safe even when the scale vanishes.

For the [known-law path calculation](UniformRate.lean#L21), the weights and rates can vary over the entire parameter box. They enter as ordinary inputs. The [program](UniformRateCode.lean) computes $(1-y/n^j)^{n^j}$ for each rate $y$. With $j\ge M+1$, the [probability of any change](UniformRateProbability.lean) in the posterior draws, using the same words as the exact procedure, is at most $\ell(1+\ell R^2)n^{-M}$. On the [common event](UniformRateEvent.lean), all four estimates hold for every eligible pair. A [fixed-law variant](UniformWalkKnown.lean#L18) can use one exponential per type instead. The fitted estimators need no knowledge of the true rates. For a candidate specified by two endpoint functions, [the final multiplication](UniformWalk.lean) takes their values at the vertex degrees as inputs.

## Replicated networks

The arithmetic theorem [UniformFour.full](UniformFour.lean#L101) covers every supplied value, graph, feature observation and seed for each fixed pattern of available information. The [horizon](UniformHorizon.lean) uses two square roots and comparisons. The ordered [candidate computation](UniformLists.lean) scans a fine grid and removes nearby entries. This implements the list guarantees by an alternative construction. [Membership and order](UniformCandidateSpec.lean) identify the exact lists used by the statistical rule.

The [search](UniformPacketRaw.lean) charges for the full seed even for an empty list. It shares the same posterior and coloring words across candidates within each network. The [score and comparison steps](UniformPacket.lean) preserve failed normalizations, penalties and the tie convention. The same rule satisfies the bound in the full recovery window and attains the minimax limit below and at the boundary.

## One network

In [UniformFive.full](UniformFive.lean#L149), the same polynomial works for every threshold parameter $c_2$ for which the prescribed step count is at most $n$. [The statistical proof](TrialRisk.lean) verifies this condition for every sufficiently large fixed $c_2$ and all sufficiently large $n$. The polynomial is chosen before $c_2$. The estimator uses no optional information about the population.

The [threshold program](UniformThreshold.lean) computes the dyadic scale, the two integer loop bounds and the acceptance threshold. The [decision](UniformDecision.lean) combines the scale and fourth-trace tests, attenuation and the [probe](UniformProbe.lean). [Clipping](UniformClip.lean) uses a sequence of rank-one inverse updates. The programs cover zero denominators and dimensions with no complete block. [The ordered scan](UniformTrialScan.lean) identifies the first accepted index and the clipped output. It returns zero when all trials fail.

By [draws_eq](UniformFive.lean#L37), in addition to the posterior and coloring bits, the program charges for one shared $n$ by $p$ Gaussian matrix and one independent $p$-dimensional starting vector per trial. With $N$ positions in the [finite order](UniformEnumeration.lean), this gives $np+Np$ scalar Gaussian draws. The bound sums the work over all $N$ positions even if the search stops earlier.

## Cycle scores

[Uniform.Score.lemma31](UniformLemma31.lean#L63) proves Lemma 25 in the paper. For a symmetric real matrix of size $n$ and an $n$ by $p$ real data matrix, [generate](UniformOrders.lean) produces all scores of orders one through $M$. One shared square root supplies the scale. The operation bound is $(2(n+p+M)+10)^{139}$. The exponent 42 in the [earlier proof](Lemma31.lean#L57) applies to the model with free literals.

The [coefficient recurrence](UniformWeightsSweep.lean) generates interpolation weights. The [interpreter](UniformExecute.lean) charges for each invocation. The [table programs](UniformSlot.lean) evaluate the two matrix recurrences and the [feature coefficients](UniformFeatureLower.lean). The theorem covers zero dimensions, empty output lists, nonzero divisors, valid table accesses and safety of the interpolation rows.

## Verification

Follow the [build and replay instructions](README.md). After kernel replay with `--dependencies`, run `python check_uniform.py`. This checks the compiled proof and generator dependencies, including the separation of the new arithmetic proofs from the old existence certificates. It also checks that the finite-input evaluators and their code builders have no dependency on the population class, the population or its statistical setup.

[Small executable checks](tools/Generators.lean) exercise both builders, trial and seed counts, arithmetic on two supplied rates, an empty score range, a matrix with no rows, an empty probe and a block wider than the available history. After building, run `lake env lean -j1 tools/Generators.lean`. These examples inspect the generated instructions. The exponent in the score bound is large, and expanding even low-order expressions into trees can require substantial memory. The checks avoid expanding the full score formulas for positive matrix dimensions.
