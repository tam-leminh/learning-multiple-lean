# Stage 6 of the verification

The [result register](RESULTS.md) maps the original numbers in the Lean names and headings below to the current manuscript.

## Lemma 13

[lemma13](Lemma13.lean#L33) constructs one segment of population laws at each fixed $0<\lambda<1$. The covariance is $c-s$ for $-r\le s\le r$. The three quantities that the learner may know stay fixed on the segment. For any bounded range of aspect ratios, the total variation distance between the **observed** laws at $s,t$ is at most $C\sqrt m\,|s-t|$ for all sufficiently large $n$ and all $m\ge1$. The constants and the lower bound on $n$ are independent of $m$.

[The loading construction](LoadCurve.lean) changes several coordinates while preserving feasibility. [The derivative bounds](LoadFisher.lean) use a signed change of basis and slightly larger atom masses to control the retained likelihood. On the exceptional event the cost of revealing the loadings is of order $n$ per squared step and the probability is of order $1/n$. Together these bounds give a squared Hellinger estimate for one observation. [The product argument](LoadTensor.lean) keeps the square root of the number of networks when passing to total variation.

## Lemma 14

[lemma14](Lemma14.lean#L69) proves the guarantee for the first accepted profile from a single network. The fit, posterior sampling, candidate order and common noise for the attenuated features all enter the probability calculation. The proof uses [deterministic blocks of queries](TrialCalibration.lean) and [a transfer to the observed experiment](TrialRawTransfer.lean). It controls the trials jointly, so choosing the first passing candidate preserves the error bound. For every sufficiently large fixed $c_2$, the selected profile is within $2\sqrt{c_2\rho_n}$ of the truth with probability at least $1-C/n^2$.

## Theorem 5

[Part (i)](Theorem5First.lean#L17) proves both bounds on the minimax mean squared error on the same range of $n,p,m$. The [three single-network statistics](RowStatsEstimates.lean) have means $\nu\sqrt{p/n}$, $D$ and $\nu\sqrt{p/n}\,D(1+C_{ab})$. These means are exact at finite $n$, which matters because $m$ is unrestricted. [Uniform second moments](RowStatsConstants.lean) control the sample averages. [Clipping both denominators](RowStatsRatio.lean) to an interval containing their population values gives the [upper bound](RowStatsUpper.lean) for a rule that ignores the supplied parameters. [Two points](LoadTwoPoint.lean#L77) on the segment of Lemma 13 give the lower bound for randomized rules even when all three parameters are supplied.

[Part (ii)](Theorem5Second.lean#L19) fixes one positive window constant before the level sequence, dimensions and fixed network count. [The lower bound](RegimeWindow.lean) applies to every positive tolerance tending to zero. The minimax probability of exceeding that tolerance tends to one for fewer than $2d$ networks. The rule attaining the error curve gives consistency with $2d$ networks. Extra observations can be discarded.

[Part (iii)](UniformTheorem5.lean#L19) uses Lemma 14 and [the profile inversion bound](TrialRisk.lean). The rule knows the parameter bounds, including an upper endpoint $\Lambda$ for the compact range of levels in the parameter space. It does not receive the actual level. Its error is at most $C\sqrt{\rho_n}$ with probability at least $1-C/n^2$ uniformly over the separated class.

The uniform [lemma14](UniformLemma14.lean#L18) identifies the returned trial index and its clipped report. The [joint result](UniformDesignTheorem5.lean#L24) gives the trial guarantee, covariance error and risk for the same [finite design](UNIFORM.md#finite-design-inputs). The [generated program](UniformFive.lean) computes the dyadic scale, step count, block width and threshold, then scans the levels and candidates in order. It charges for each trial, including the path matrix, the fourth trace, the inverse updates and the probe. The [all-size bound](UniformTotalTrial.lean#L82) holds for every input, seed and real threshold. The [step count](UniformTotalTrial.lean#L19) never exceeds $n$, since the dyadic scale and the fraction of steps are both at most one. For sufficiently large fixed thresholds, one event gives both the strict profile guarantee and the covariance error bound. The [earlier proof](Theorem5Third.lean#L19) allows fixed literals at each size.

[Theorem 5(iii) for every size](UniformTotalTheorem5.lean#L22) fixes a single calibration, estimator and polynomial for all sufficiently large separation constants. It enlarges the statistical constant to cover the initial sizes and includes [normalization of the experiment](UniformTotalModel.lean#L59) whenever the conditional edge probabilities are valid. The [arithmetic proof](UNIFORM.md#every-sample-size) handles every input, including zero dimensions.

The [draw count](UniformFive.lean#L37) includes the posterior and coloring words, a shared Gaussian matrix and one Gaussian start per trial. Each scalar Gaussian draw is a primitive. The [arithmetic model](UNIFORM.md#cost-model) excludes bit complexity and simulation of the Gaussian draws from bits.

## Lemma 30

[lemma30](Lemma30.lean#L65) allows the weight matrix and loading vector to be dependent. The Gaussian direction and noise are independent of the pair. The [simultaneous bound](Lemma30.lean#L36) holds on one measurable event of probability tending to one. Every unit top right singular vector has absolute cosine with the signal direction bounded below by the same positive constant, including when the largest singular value has multiplicity greater than one.

[SpikeNoise](SpikeNoise.lean) obtains the sharp Gaussian noise bound by comparison on finite covers. The resolvent argument removes a row at a time and uses [tail estimates](SpikeRowTails.lean) and [symmetry](SpikeSign.lean) to bound the terms in the signal direction. The [direction estimate](SpikeRecovery.lean#L78) also applies to sufficiently accurate maximizers. This permits the [measurable choice](SpikeDirection.lean) used in Proposition 1(ii) to incur an error of $1/n$ in the squared objective.

## Proposition 1

[Part (i)](Proposition1First.lean#L48) bounds the expected absolute overlap for every measurable estimation rule, including a randomized rule. [The population formulation](PropOneNullExpectation.lean#L74) permits the population and the number of classes to vary with the dimension. [The overlap bound](Proposition1First.lean#L27) uses a direct Gram matrix calculation and a comparison with a reference law. It avoids a choice of posterior versions and requires no uniform separation of the propensities.

[Part (ii)](Proposition1Second.lean#L32) fixes a law above the boundary. [Path weights](PropOneWeights.lean) use the true law with any finite number of classes and a smooth rational function for spectral clipping. [Splitting the noise](PropOneSplit.lean) produces two conditionally independent observations. The [joint bounds](PropOneControl.lean) allow the direction estimated from one observation to be used in [sign prediction](PropOneSigns.lean) from the other. [The loading count](PropOneLoads.lean) and [conditional decision bound](PropOneDecision.lean) give a fixed positive overlap with probability tending to one.

[Fixing the seed](PropOneFix.lean#L76) averages over both the posterior sampling table and the additional noise. The [resulting rules](PropOneRaw.lean#L96) are deterministic measurable functions of the observed graph and features for each dimension pair. The lower bound on absolute overlap is independent of the dimension sequence and the requested error probability.
