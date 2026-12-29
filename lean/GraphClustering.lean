module

public import ArcBayes
public import CycleDiagChainsTotal
public import CycleGammaBounds
public import DegreeFinite
public import Lemma18Bits
public import Lemma21
public import Lemma30
public import MatrixSearchEstimator
public import Pairs
public import PathPatternChainCount
public import PathSampleGraphLaw
public import Proposition1Second
public import Proposition3Growing
public import Sufficiency
public import Theorem4First
public import Theorem4Rates
public import Theorem5First
public import Theorem5Second
public import Theorem5Third
public import CycleDiagram70
public import CycleSharpChain
public import CycleSharpChainBase
public import CycleSharpCount
public import CycleSharpEstimate
public import CycleSharpExcess
public import CycleSharpNet
public import CycleSharpNetBase
public import CycleSharpNetCost
public import CycleSharpNetCount
public import CycleSharpPosition
public import CycleSharpSlot
public import CycleSharpUnit
public import Lemma22Sharp
public import LikelihoodOriginalChoice
public import LikelihoodOriginalDecay
public import LikelihoodOriginalGain
public import LikelihoodOriginalJoint
public import PressureOriginalCombine
public import PressureOriginalCombineDirect
public import PressureOriginalEmp
public import PressureOriginalEmpBase
public import PressureOriginalEmpIntegral
public import PressureOriginalEmpMeas
public import PressureOriginalEmpMoment
public import PressureOriginalEmpRamp
public import PressureOriginalEmpSeries
public import PressureOriginalF
public import PressureOriginalFBound
public import PressureOriginalFTC
public import PressureOriginalFTCBase
public import PressureOriginalFTCGood
public import PressureOriginalFTCLog
public import PressureOriginalFar
public import PressureOriginalFarDirect
public import PressureOriginalField
public import PressureOriginalIntegral
public import PressureOriginalIntegralBase
public import PressureOriginalIntegralError
public import PressureOriginalIntegrated
public import PressureOriginalIntegratedBase
public import PressureOriginalLoad
public import PressureOriginalLog
public import PressureOriginalLogBase
public import PressureOriginalMax
public import PressureOriginalMaxBase
public import PressureOriginalMaxDeriv
public import PressureOriginalMaxJensen
public import PressureOriginalMesh
public import PressureOriginalMeshBase
public import PressureOriginalMeshFar
public import PressureOriginalMeshPair
public import PressureOriginalMu
public import PressureOriginalMuBase
public import PressureOriginalMuDeriv
public import PressureOriginalMuDiff
public import PressureOriginalMuLaw
public import PressureOriginalPair
public import PressureOriginalPairAtoms
public import PressureOriginalPairDerivation
public import PressureOriginalPairEntropy
public import PressureOriginalPairLaw
public import PressureOriginalPairStirling
public import PressureOriginalPoint
public import PressureOriginalPost
public import PressureOriginalPostBase
public import PressureOriginalPostDominate
public import PressureOriginalRetained
public import Lemma25Original
public import LikelihoodOriginalDensity
public import LikelihoodOriginalSplit
public import LikelihoodOriginalUniform
public import Lemma25Paper
public import LikelihoodPaperDensity
public import LikelihoodPaperEstimate
public import LikelihoodPaperField
public import LikelihoodPaperUniform
public import PressurePaperCombine
public import PressurePaperDenom
public import PressurePaperDenomBase
public import PressurePaperFar
public import PressurePaperMesh
public import PressurePaperMeshBase
public import PressurePaperMeshFar
public import PressurePaperMixture
public import PressurePaperPair
public import PressurePaperPairCost
public import PressurePaperPairLaw
public import PressurePaperPairProducts
public import PressurePaperPost
public import PressurePaperTail
public import PressurePaperUniform
public import UniformBits
public import UniformBitsDecode
public import UniformBitsDraw
public import UniformBitsExpr
public import UniformBitsHot
public import UniformBitsReplace
public import UniformCert
public import UniformCycleExpr
public import UniformCycleFeatures
public import UniformCycleTable
public import UniformCycleTableCost
public import UniformDyadic
public import UniformDyadicAt
public import UniformDyadicBase
public import UniformDyadicCost
public import UniformDyadicFit
public import UniformDyadicGraph
public import UniformDyadicLookup
public import UniformExecute
public import UniformExp
public import UniformExpBase
public import UniformExpr
public import UniformFactorial
public import UniformFit
public import UniformGrid
public import UniformGridBuild
public import UniformGridEnum
public import UniformGridPoint
public import UniformGridProgram
public import UniformGridSelect
public import UniformLemma31
public import UniformMatrix
public import UniformMatrixBase
public import UniformMatrixShift
public import UniformMulti
public import UniformOrder
public import UniformOrders
public import UniformOuter
public import UniformPosterior
public import UniformPosteriorBits
public import UniformPosteriorRow
public import UniformRidge
public import UniformRidgeExpr
public import UniformScore
public import UniformSlot
public import UniformSlotMatrix
public import UniformSlotMatrixBase
public import UniformTrace
public import UniformTraceBase
public import UniformTraceRec
public import UniformWeights
public import UniformWeightsSweep
public import UniformBinary
public import UniformFitJoint
public import UniformPathPosterior
public import UniformPropensity
public import UniformSelect
public import UniformDraw
public import UniformEnumeration
public import UniformSweep
public import UniformHorizon
public import UniformTrialCandidate
public import UniformTrialPass
public import UniformTrialScan
public import UniformTrialTest
public import UniformFeatureLower
public import UniformLemma21
public import UniformTheorem4
public import UniformTheorem5
public import UniformWalkKnown
public import UniformLemma14
public import UniformWindow
public import UniformRate
public import UniformDesignDegrees
public import UniformDesignTheorem4
public import UniformDesignTheorem5
public import UniformTotalFour
public import UniformTotalLists
public import UniformTotalPaths
public import UniformTotalTheorem5
public import UniformTotalModel
public import UniformTotalTrial
meta import Lean.Util.CollectAxioms
meta import Lean.Meta.InferType

open Lean GraphClustering


-- GraphClustering.Angular
private meta def auditBlock0 : Array Name := #[
  ``Angular.log_upper, ``Angular.cone_pos, ``Angular.cone_eq, ``Angular.exponent_le,
  ``Angular.pdf_bound, ``Angular.slope_bound, ``Angular.ray_bound, ``Angular.upperMass_int,
  ``Angular.density_int, ``Angular.slice_zero, ``Angular.on_slice, ``Angular.mretain,
  ``Angular.density_retain, ``Angular.angular_density, ``Angular.density_support,
  ``Angular.density_compare, ``Angular.density_bound, ``Angular.angular_envelope,
  ``Angular.mfeature, ``Angular.pair_feature, ``Angular.cosine_id, ``Angular.coeff_sq,
  ``Angular.inside, ``Angular.coord_pos, ``Angular.y_mem, ``Angular.length_at, ``Angular.y_coord,
  ``Angular.coord_y, ``Angular.coord_deriv, ``Angular.coord_image, ``Angular.coord_inj,
  ``Angular.ray_integral, ``Angular.mcoord, ``Angular.mrayMass, ``Angular.ray_gaussian,
  ``Angular.unit, ``Angular.scaled_eq, ``Angular.mscaled, ``Angular.ray_norm, ``Angular.ray_scaled,
  ``Angular.mdir, ``Angular.macross, ``Angular.mray, ``Angular.mslice, ``Angular.mfiber,
  ``Angular.mdensity, ``Angular.fiber_int, ``Angular.across_dot, ``Angular.across_norm,
  ``Angular.splice_dot, ``Angular.splice_norm, ``Angular.splice_law, ``Angular.split_gaussian,
  ``Angular.coordinate_law, ``Angular.coordinate_ne, ``Angular.gaussian_ne, ``Angular.across_ne,
  ``Angular.gauss_square, ``Angular.gauss_length, ``Angular.across_length, ``Angular.mlike,
  ``Angular.shift_real, ``Angular.shift_fin, ``Angular.shift, ``Angular.like_product,
  ``Angular.kernel, ``Angular.linear_exp]

-- GraphClustering.GraphSample
private meta def auditBlock1 : Array Name := #[
  ``GraphSample.bayes_tail, ``GraphSample.failure_meas, ``GraphSample.bayes_lower,
  ``GraphSample.bayes_curve, ``GraphSample.tail_le_fixed, ``GraphSample.fixed_le_risk,
  ``GraphSample.attains, ``GraphSample.below_window, ``GraphSample.prior_bound,
  ``GraphSample.price_limit, ``GraphSample.arc_lower, ``GraphSample.common_info,
  ``GraphSample.at_level, ``GraphSample.failure_pull, ``GraphSample.prior_to_tail,
  ``GraphSample.prior_cube, ``GraphSample.mse_lower, ``GraphSample.matching_of_lower,
  ``GraphSample.rate_arithmetic, ``GraphSample.estimator_mse_bound, ``GraphSample.mse_upper,
  ``GraphSample.tail_upper, ``GraphSample.measurable_display, ``GraphSample.complete_eq,
  ``GraphSample.average, ``GraphSample.transfer, ``GraphSample.measurable_error,
  ``GraphSample.searchRisk_antitone, ``GraphSample.searchRisk_bound, ``GraphSample.lemma7_i,
  ``GraphSample.measurable_forget, ``GraphSample.measurable_aux, ``GraphSample.measurable_complete,
  ``GraphSample.shift_eq, ``GraphSample.observe_preserving, ``GraphSample.chance_pull,
  ``GraphSample.best_map, ``GraphSample.view_prob, ``GraphSample.observable,
  ``GraphSample.right_sub_left, ``GraphSample.right_le_left, ``GraphSample.strip_subset,
  ``GraphSample.sample_eq, ``GraphSample.strip_cover, ``GraphSample.sample_preimage,
  ``GraphSample.measurable_sample, ``GraphSample.sample_mass, ``GraphSample.row_nonneg,
  ``GraphSample.row_total, ``GraphSample.draw_measurable, ``GraphSample.draw_joint,
  ``GraphSample.probabilities_nonneg, ``GraphSample.sample_draw, ``GraphSample.measurable_refresh,
  ``GraphSample.integrate_draw, ``GraphSample.refreshed_section, ``GraphSample.refresh_preserving,
  ``GraphSample.clip_good, ``GraphSample.clipped_point, ``GraphSample.clipped_integral,
  ``GraphSample.failure_le_loss, ``GraphSample.tail_le_mse, ``GraphSample.tail_le_of_mse_le,
  ``GraphSample.mse_ge_of_tail_ge, ``GraphSample.shell_pos, ``GraphSample.shell_le,
  ``GraphSample.shell_succ, ``GraphSample.approx_shell, ``GraphSample.profile_pointwise,
  ``GraphSample.shell_weight, ``GraphSample.shell_probability, ``GraphSample.integrated_tail,
  ``GraphSample.risk_antitone, ``GraphSample.graph_prob, ``GraphSample.law_first,
  ``GraphSample.procedure_failure, ``GraphSample.procedure_risk, ``GraphSample.procedure_curve,
  ``GraphSample.ArcBound.uniform, ``GraphSample.minimum_pos, ``GraphSample.curve_rule,
  ``GraphSample.shuffle_preserving, ``GraphSample.iid_map, ``GraphSample.iid_pairs,
  ``GraphSample.original_prob, ``GraphSample.replace_preserving,
  ``GraphSample.replaceAll_preserving, ``GraphSample.lemma13, ``GraphSample.two_point_loss,
  ``GraphSample.two_point_mse, ``GraphSample.subcritical_lower, ``GraphSample.window_critical,
  ``GraphSample.prior_miss, ``GraphSample.best_lower, ``GraphSample.tail_by_more,
  ``GraphSample.tail_one, ``GraphSample.window_few, ``GraphSample.ArcBound.consistent,
  ``GraphSample.consistent_tail, ``GraphSample.no_limit]

-- GraphClustering
private meta def auditBlock2 : Array Name := #[
  ``momentBound_tendsto_zero, ``necessity_of_equation18, ``brownian_survive, ``product_total,
  ``finite_mgf, ``finite_tail, ``finite_tail_opt, ``exclusionBound_tendsto_zero,
  ``score_exclusion_le, ``eventual_score_exclusion, ``gaussian_survive,
  ``boundaryHorizon_scale_tendsto, ``cycleTime_bounds, ``cycleTime_horizon_tendsto,
  ``innermostTerm_tendsto_zero, ``interval_bound, ``lemma11, ``lemma12_first, ``lemma12_second,
  ``lemma14, ``lemma16_first, ``lemma16_second, ``lemma18_true, ``lemma18_fitted, ``lemma18_joint,
  ``lemma18_bounds, ``lemma21, ``loading_log_integrable, ``loading_law_bound, ``loading_bound,
  ``loading_condExp, ``loading_constants, ``loading_even_point, ``loading_even,
  ``loading_integrable, ``loading_kernel_bounds, ``loading_log_gap, ``loading_moments,
  ``loading_odd, ``loading_odd_point, ``loading_cosh, ``loading_sinh, ``loading_cosh_lower,
  ``loading_exp_lower, ``bestSuccess_le, ``necessity_of_restricted_moments, ``testTime_tendsto,
  ``testM_decay, ``score_separation, ``pairMass_eq, ``restriction_of_pair_bound,
  ``profileMoment_bound, ``profilePaths_hasSum, ``profileOverlap_bound, ``profile_overlap,
  ``randomization_density, ``restricted_randomization_density, ``randomized_interval_bound,
  ``restricted_interval_bound, ``shellSum_le, ``shellSum_tendsto_zero,
  ``boundaryTolerance_tendsto_zero, ``exists_arcsine_bound_lt,
  ``uniformConsistency_of_arcsine_bound, ``theorem2_i, ``theorem2, ``theorem4_curve,
  ``theorem4_first, ``theorem4_ii, ``theorem5_i, ``theorem5_ii, ``theorem5_iii]

-- GraphClustering.BrownianBelow
private meta def auditBlock3 : Array Name := #[
  ``BrownianBelow.Grid.lower, ``BrownianBelow.Grid.mono, ``BrownianBelow.Grid.variance_eq,
  ``BrownianBelow.below_eq, ``BrownianBelow.below_mono, ``BrownianBelow.region_meas,
  ``BrownianBelow.record_meas, ``BrownianBelow.below_meas, ``BrownianBelow.Grid.indep,
  ``BrownianBelow.Grid.indicator_centered, ``BrownianBelow.below_zero, ``BrownianBelow.root_zero,
  ``BrownianBelow.width_pos, ``BrownianBelow.Grid.half_width, ``BrownianBelow.Grid.half_split,
  ``BrownianBelow.Grid.Q_half, ``BrownianBelow.independent_interval,
  ``BrownianBelow.normal_integrable, ``BrownianBelow.centered, ``BrownianBelow.sixth_nonneg,
  ``BrownianBelow.normal_moment, ``BrownianBelow.normal_interval, ``BrownianBelow.root_nonneg,
  ``BrownianBelow.root_pos, ``BrownianBelow.root_mono, ``BrownianBelow.root_power,
  ``BrownianBelow.root_size, ``BrownianBelow.weight_nonneg, ``BrownianBelow.weight_summable,
  ``BrownianBelow.root_step, ``BrownianBelow.size_pos, ``BrownianBelow.size_half,
  ``BrownianBelow.recursion, ``BrownianBelow.integrable_gap, ``BrownianBelow.gap_nonneg,
  ``BrownianBelow.D_zero, ``BrownianBelow.Q_nonneg, ``BrownianBelow.Q_zero,
  ``BrownianBelow.overshoot, ``BrownianBelow.gap_step, ``BrownianBelow.Grid.D_step]

-- GraphClustering.GaussianPath
private meta def auditBlock4 : Array Name := #[
  ``GaussianPath.compare_meas, ``GaussianPath.Prefix.law, ``GaussianPath.Prefix.same_grid,
  ``GaussianPath.read_meas, ``GaussianPath.brownian_grid, ``GaussianPath.form_meas,
  ``GaussianPath.proj_ext, ``GaussianPath.read_gaussian, ``GaussianPath.grid_form,
  ``GaussianPath.time_mono, ``GaussianPath.time_min, ``GaussianPath.comparison_min,
  ``GaussianPath.Prefix.comparison, ``GaussianPath.Prefix.variance, ``GaussianPath.truncate,
  ``GaussianPath.Prefix.centered, ``GaussianPath.Prefix.pure, ``GaussianPath.corollary23_path]

-- GraphClustering.BrownianSurvive
private meta def auditBlock5 : Array Name := #[
  ``BrownianSurvive.depth_zero, ``BrownianSurvive.depth_mem, ``BrownianSurvive.depth_lower,
  ``BrownianSurvive.mean_step, ``BrownianSurvive.depth_upper, ``BrownianSurvive.depth_cs,
  ``BrownianSurvive.charge_nonneg, ``BrownianSurvive.charge_le, ``BrownianSurvive.charge_budget,
  ``BrownianSurvive.charge_cover, ``BrownianSurvive.size_sum, ``BrownianSurvive.moment_lower,
  ``BrownianSurvive.depth_centered, ``BrownianSurvive.square_variance,
  ``BrownianSurvive.second_step, ``BrownianSurvive.falling_upper]

-- GraphClustering.Coupling
private meta def auditBlock6 : Array Name := #[
  ``Coupling.corollary23_rate, ``Coupling.tv_bound, ``Coupling.common, ``Coupling.Joint.prob,
  ``Coupling.fill, ``Coupling.err_pos, ``Coupling.err_bound, ``Coupling.err_decay,
  ``Coupling.growth, ``Coupling.mixed_meas, ``Coupling.discrepancy_meas, ``Coupling.triangle,
  ``Coupling.Smooth.error, ``Coupling.smoothed_coupling, ``Coupling.pull, ``Coupling.readback,
  ``Coupling.extend, ``Coupling.normal_tail, ``Coupling.normal_two, ``Coupling.finite_union,
  ``Coupling.large_meas, ``Coupling.perturbation, ``Coupling.horizon_one, ``Coupling.power_bound,
  ``Coupling.reserve_inf, ``Coupling.reserve_small, ``Coupling.horizon_le, ``Coupling.cutoff_exp,
  ``Coupling.quarter_bound, ``Coupling.log_allowance, ``Coupling.reserve_margin, ``Coupling.log_inf,
  ``Coupling.small_half, ``Coupling.cutoff_decay, ``Coupling.simultaneous,
  ``Coupling.differ_measurable, ``Coupling.shrink, ``Coupling.pull_left, ``Coupling.image_joint,
  ``Coupling.match_exists, ``Coupling.difference_meas, ``Coupling.difference_integrable,
  ``Coupling.difference_bound, ``Coupling.mixed_bound, ``Coupling.score_nonneg,
  ``Coupling.coefficient_pos, ``Coupling.perturb_cost, ``Coupling.widths, ``Coupling.cost_rate,
  ``Coupling.mcenter, ``Coupling.mshifted, ``Coupling.mplain, ``Coupling.plain_law,
  ``Coupling.measurable_perturb, ``Coupling.perturb_map, ``Coupling.smooth_exists,
  ``Coupling.proj_meas, ``Coupling.Smooth.first, ``Coupling.Smooth.second,
  ``Coupling.Smooth.unperturbed, ``Coupling.Smooth.left_noise, ``Coupling.Smooth.right_noise]

-- GraphClustering.Probe
private meta def auditBlock7 : Array Name := #[
  ``Probe.false_alarm, ``Probe.signal_miss, ``Probe.reject_bound, ``Probe.null_bound,
  ``Probe.test_guarantee, ``Probe.corollary27, ``Probe.corollary27_exists, ``Probe.signal26,
  ``Probe.null26, ``Probe.lemma26, ``Probe.Move.append, ``Probe.Move.reduce, ``Probe.Move.energy,
  ``Probe.Move.difference, ``Probe.Move.change_le, ``Probe.pos_unit, ``Probe.minverse,
  ``Probe.mclip, ``Probe.one_eval, ``Probe.fourth_sq, ``Probe.clip_unit, ``Probe.Diagonal.clip_spec,
  ``Probe.clip_ratio, ``Probe.eig_bounds, ``Probe.clip_bounds, ``Probe.probRate_pos,
  ``Probe.holds_bound, ``Probe.live_iff, ``Probe.rec_bound, ``Probe.energy_bound,
  ``Probe.trial_move, ``Probe.Good.raw_low, ``Probe.Good.w, ``Probe.raw_decomp,
  ``Probe.Good.component, ``Probe.Good.control, ``Probe.Controlled.hit_small, ``Probe.Good.bnorm,
  ``Probe.Good.q, ``Probe.projection_mgf, ``Probe.mcrossTerm, ``Probe.cross_bound,
  ``Probe.cross_draw, ``Probe.cross_cost, ``Probe.cross_tail, ``Probe.design_exists,
  ``Probe.Design.top_pos, ``Probe.root_window, ``Probe.Design.observable, ``Probe.Window.small,
  ``Probe.Window.block, ``Probe.Window.scale, ``Probe.Window.atMost, ``Probe.Window.short,
  ``Probe.diagonalize, ``Probe.Diagonal.bound, ``Probe.Diagonal.trace, ``Probe.Diagonal.pow,
  ``Probe.Diagonal.sum, ``Probe.basis_pair, ``Probe.basis_energy, ``Probe.Diagonal.form,
  ``Probe.Diagonal.norm_sq, ``Probe.Diagonal.opBound, ``Probe.Diagonal.sym, ``Probe.energy_pos,
  ``Probe.energy_mgf, ``Probe.energy_tail, ``Probe.denominator_bounds, ``Probe.remainder_bound,
  ``Probe.Good.identity, ``Probe.Good.recursion, ``Probe.int_massOf, ``Probe.meas_bad,
  ``Probe.bad_bound, ``Probe.mbad, ``Probe.step_fail, ``Probe.success_bound, ``Probe.shifted_step,
  ``Probe.run_ready, ``Probe.mrun, ``Probe.fresh_run, ``Probe.draw_ready, ``Probe.expose,
  ``Probe.mdraw, ``Probe.maverage, ``Probe.expose_random, ``Probe.coordinate_measurable,
  ``Probe.coordinate_nonzero, ``Probe.Frame.coordinate_free, ``Probe.unitize_unit,
  ``Probe.unitize_free, ``Probe.normalize_measurable, ``Probe.normalize_eq, ``Probe.normalize_spec,
  ``Probe.tr_continuous, ``Probe.tr_one, ``Probe.tr_rank, ``Probe.cut_continuous, ``Probe.cut_apply,
  ``Probe.cut_symm, ``Probe.cut_free, ``Probe.Frame.tr_cut, ``Probe.Frame.image, ``Probe.Frame.proj,
  ``Probe.Frame.invariant, ``Probe.Frame.energy, ``Probe.Frame.contract, ``Probe.empty_frame,
  ``Probe.Frame.extend, ``Probe.Frame.last, ``Probe.Frame.before, ``Probe.free_succ,
  ``Probe.free_update, ``Probe.Frame.nonzero, ``Probe.fresh_start, ``Probe.fresh_random_start,
  ``Probe.Fresh.transpose, ``Probe.Fresh.expose, ``Probe.Fresh.query, ``Probe.Fresh.next,
  ``Probe.matrix_continuous, ``Probe.matrix_pair, ``Probe.outer_continuous, ``Probe.outer_pair,
  ``Probe.matrix_outer, ``Probe.matrix_sub, ``Probe.matrix_transpose, ``Probe.noise_transpose,
  ``Probe.erase_continuous, ``Probe.erase_pair, ``Probe.erase_kill, ``Probe.norm_expose,
  ``Probe.char_transpose, ``Probe.split_law, ``Probe.fresh_col, ``Probe.mcolOK, ``Probe.mrowOK,
  ``Probe.mgood, ``Probe.colOK_indep, ``Probe.fail_and, ``Probe.col_fail, ``Probe.row_fail,
  ``Probe.ready_zero, ``Probe.ready_column, ``Probe.middle_row, ``Probe.Trial.weighted,
  ``Probe.mpastSum, ``Probe.Trial.past_eq, ``Probe.Trial.exp_bound, ``Probe.Trial.block_exp,
  ``Probe.Trial.block_tail, ``Probe.quadratic_mgf, ``Probe.normalized_mgf, ``Probe.mul_eval,
  ``Probe.square_eval, ``Probe.sym_inner, ``Probe.sym_adjoint, ``Probe.sym_square, ``Probe.gram_sym,
  ``Probe.gram_tr_bound, ``Probe.ex_finite, ``Probe.ex_zero, ``Probe.ex_pos, ``Probe.ex_shift,
  ``Probe.norm_mgf, ``Probe.muntilHit, ``Probe.Trial.unhit, ``Probe.Trial.first_cross,
  ``Probe.Trial.maximum, ``Probe.ζ_cost, ``Probe.fluctuation_bound, ``Probe.mupdate, ``Probe.mapply,
  ``Probe.mcomp, ``Probe.mcut, ``Probe.mcolumn, ``Probe.mrow, ``Probe.shift_square,
  ``Probe.shifted_norm_tail, ``Probe.Regime.op', ``Probe.Regime.norm_product, ``Probe.Regime.LG,
  ``Probe.Regime.soft, ``Probe.Regime.mean_sq, ``Probe.Regime.mean_small, ``Probe.colShift_bound,
  ``Probe.shift_op, ``Probe.column_norm_tail, ``Probe.right_sq, ``Probe.Regime.msmall,
  ``Probe.Regime.row_amount, ``Probe.row_norm_tail, ``Probe.ratio_le, ``Probe.second_upper,
  ``Probe.small_clipped, ``Probe.compressed_form, ``Probe.lemma26_null, ``Probe.spike_a,
  ``Probe.spike_v, ``Probe.spike_colNoise, ``Probe.spike_w, ``Probe.spike_w_column, ``Probe.spike_b,
  ``Probe.spike_rowNoise, ``Probe.spike_q, ``Probe.proj_form, ``Probe.spike_score, ``Probe.spent_eq,
  ``Probe.spent_inner, ``Probe.spent_nonneg, ``Probe.mkeep, ``Probe.mpast, ``Probe.keep_old,
  ``Probe.keep_extend, ``Probe.past_run, ``Probe.past_draw, ``Probe.past_prefix,
  ``Probe.along_sample, ``Probe.Along.saved, ``Probe.Along.spent_sum, ``Probe.Along.align_energy,
  ``Probe.Along.cross_energy, ``Probe.Along.total, ``Probe.Along.control, ``Probe.Along.totals,
  ``Probe.input_bounds, ``Probe.clip_slope, ``Probe.trace_clip, ``Probe.trace_after,
  ``Probe.Trial.mstate, ``Probe.Trial.mvalue, ``Probe.Trial.start_unit, ``Probe.Trial.step,
  ``Probe.Along.missing, ``Probe.proj_adjust, ``Probe.Along.projection, ``Probe.Along.maintain,
  ``Probe.Along.active, ``Probe.read_column, ``Probe.read_row, ``Probe.free_preserved,
  ``Probe.Fresh.middle, ``Probe.Fresh.after, ``Probe.Fresh.pair_law, ``Probe.Regime.npos,
  ``Probe.Regime.ppos, ``Probe.Regime.Lpos, ``Probe.Regime.Lone, ``Probe.Regime.Dpos,
  ``Probe.Regime.Gone, ``Probe.Regime.Gpos, ``Probe.Regime.rerr, ``Probe.Regime.kr,
  ``Probe.Regime.ratio, ``Probe.Regime.gamma]

-- GraphClustering.Probe
private meta def auditBlock8 : Array Name := #[
  ``Probe.Active.fs, ``Probe.Active.fks, ``Probe.Active.krem, ``Probe.linear_law, ``Probe.mex,
  ``Probe.ex_tail, ``Probe.ex_abs_tail, ``Probe.linear_mgf, ``Probe.minner, ``Probe.mcompK,
  ``Probe.mscore, ``Probe.score_measurable, ``Probe.mstatistic, ``Probe.draw_a, ``Probe.score_null,
  ``Probe.align_zero, ``Probe.Short.live_of_small, ``Probe.Short.step, ``Probe.Short.stays,
  ``Probe.Short.reject, ``Probe.malign, ``Probe.mspent, ``Probe.mgain, ``Probe.mdrift,
  ``Probe.mleft, ``Probe.mright, ``Probe.mraw, ``Probe.mcolNoise, ``Probe.mrowNoise, ``Probe.mcross,
  ``Probe.mabs, ``Probe.mbelow, ``Probe.mactive, ``Probe.size_sq, ``Probe.left_right,
  ``Probe.left_ratio, ``Probe.mat_left, ``Probe.mat_right, ``Probe.left_le, ``Probe.right_le,
  ``Probe.mactivePart, ``Probe.mresidual, ``Probe.Regime.shift, ``Probe.Active.linear,
  ``Probe.stopped_energy, ``Probe.tilt_pos, ``Probe.tilt_spec, ``Probe.tilt_to_fail,
  ``Probe.tilt_to_fail', ``Probe.scalar_tail, ``Probe.quad_tail, ``Probe.Regime.self_aspect,
  ``Probe.large_norm_tail, ``Probe.Design.rate_pos, ``Probe.Design.prefactor_pos,
  ``Probe.Design.total_eq, ``Probe.ex_absorb, ``Probe.Window.charge_bound,
  ``Probe.Window.noise_bound, ``Probe.Window.energy_bound, ``Probe.ex_mul, ``Probe.ex_mono,
  ``Probe.ex_int, ``Probe.tilt_exact, ``Probe.tilt_bound, ``Probe.tilt_sum, ``Probe.tr_mul_comm,
  ``Probe.adj_mul, ``Probe.tr_basis, ``Probe.tr_gram, ``Probe.tr_sq, ``Probe.tr_square_nonneg,
  ``Probe.mixed_fourth, ``Probe.cut_sym, ``Probe.Frame.op, ``Probe.Frame.loss,
  ``Probe.Frame.trace_bound, ``Probe.squeeze_eval, ``Probe.squeeze_sym, ``Probe.Frame.squeeze_op,
  ``Probe.Frame.squeeze_tr, ``Probe.Frame.squeeze_fourth, ``Probe.positive_small,
  ``Probe.tuning_exists, ``Probe.Tuning.clarge, ``Probe.Tuning.cpos, ``Probe.Tuning.cone,
  ``Probe.Tuning.dpos, ``Probe.Tuning.bounds, ``Probe.Tuning.klt, ``Probe.Tuning.omega,
  ``Probe.Scale.restrict, ``Probe.Scale.small, ``Probe.backup_spec, ``Probe.ζ_draw, ``Probe.mbackup,
  ``Probe.mζ, ``Probe.mvarStep, ``Probe.scaled_sq, ``Probe.ζ_variance, ``Probe.ζ_draw_law,
  ``Probe.ζ_conditional]

-- GraphClustering.Cube
private meta def auditBlock9 : Array Name := #[
  ``Cube.expect_const, ``Cube.tilted_const, ``Cube.avg_const, ``Cube.vertex_one, ``Cube.edge_const,
  ``Cube.phi_eq, ``Cube.rStar_bounds, ``Cube.factor_pos, ``Cube.star_value, ``Cube.star_pos,
  ``Cube.smooth_strength, ``Cube.decode_triple, ``Cube.smooth_decode, ``Cube.triple_inverse,
  ``Cube.coords_zero, ``Cube.smooth_coords, ``Cube.law_triple, ``Cube.law_boundary,
  ``Cube.law_marginal, ``Cube.valid_nhds, ``Cube.gram_quad, ``Cube.gram_symm, ``Cube.smooth_gram,
  ``Cube.gram_hasSum, ``Cube.vertex_sum, ``Cube.edge_sum, ``Cube.sqrt_gap, ``Cube.prob_star,
  ``Cube.prob_total, ``Cube.prob_smooth, ``Cube.loading_prob, ``Cube.loading_support,
  ``Cube.loading_integral, ``Cube.loading_mean, ``Cube.loading_root, ``Cube.marginal_cell,
  ``Cube.marginal, ``Cube.profile_inverse, ``Cube.smooth_delta, ``Cube.smooth_move,
  ``Cube.smooth_base, ``Cube.smooth_q, ``Cube.smooth_interaction, ``Cube.smooth_level,
  ``Cube.smooth_factor, ``Cube.smooth_slope, ``Cube.smooth_target, ``Cube.smooth_gap,
  ``Cube.smooth_triple, ``Cube.Regular.eq, ``Cube.regular_nhds, ``Cube.regular_zero, ``Cube.root_eq,
  ``Cube.smooth_root, ``Cube.interaction_zero, ``Cube.level_zero, ``Cube.target_zero,
  ``Cube.gap_zero, ``Cube.slope_neg, ``Cube.triple_zero, ``Cube.calibration, ``Cube.index_card,
  ``Cube.delta_known, ``Cube.expect_axis, ``Cube.tilted_axis, ``Cube.expect_step,
  ``Cube.tilted_step, ``Cube.expect_base, ``Cube.expect_q, ``Cube.expect_r, ``Cube.cov_q,
  ``Cube.base_zero, ``Cube.q_zero, ``Cube.base_mid, ``Cube.axis_mid, ``Cube.mem_box,
  ``Cube.volume_box, ``Cube.volume_cube, ``Cube.uniform_prob, ``Cube.uniform_box_bound,
  ``Cube.negative_cube, ``Cube.uniform_strip, ``Cube.member_nhds, ``Cube.lemma20,
  ``Cube.independent_law, ``Cube.law_injective]

-- GraphClustering.Cycle.Compute
private meta def auditBlock10 : Array Name := #[
  ``Cycle.Compute.pairCov_symm, ``Cycle.Compute.pairQ_symm, ``Cycle.Compute.featureSq_eq,
  ``Cycle.Compute.trace_pair, ``Cycle.Compute.trace_block, ``Cycle.Compute.quad_pairQ,
  ``Cycle.Compute.fits_pairCov, ``Cycle.Compute.fits_pairQ, ``Cycle.Compute.drift_add,
  ``Cycle.Compute.drift_comm, ``Cycle.Compute.drift_comm_pd, ``Cycle.Compute.nil_sum,
  ``Cycle.Compute.poly_eq_zero_of_neg, ``Cycle.Compute.Alternating.pd,
  ``Cycle.Compute.Alternating.sq, ``Cycle.Compute.Alternating.drift,
  ``Cycle.Compute.Alternating.rank_one, ``Cycle.Compute.multi_zero, ``Cycle.Compute.multi_succ,
  ``Cycle.Compute.multi_deg, ``Cycle.Compute.drift_pow, ``Cycle.Compute.multi_ep,
  ``Cycle.Compute.contraction_apply, ``Cycle.Compute.contraction_ep,
  ``Cycle.Compute.contraction_ep_zero, ``Cycle.Compute.contraction_ep_vanish,
  ``Cycle.Compute.W_product_ep, ``Cycle.Compute.W_product_sum, ``Cycle.Compute.add_cost,
  ``Cycle.Compute.Fits.product_cost, ``Cycle.Compute.Fits.scale_cost, ``Cycle.Compute.fits_weighted,
  ``Cycle.Compute.fits_weighted_one, ``Cycle.Compute.trace_cost_le,
  ``Cycle.Compute.fits_matrix_product, ``Cycle.Compute.fits_numerator, ``Cycle.Compute.fits_mg,
  ``Cycle.Compute.multi_pd, ``Cycle.Compute.fits_multi, ``Cycle.Compute.fits_sum,
  ``Cycle.Compute.fits_cross, ``Cycle.Compute.fits_W_trace, ``Cycle.Compute.fits_cycle,
  ``Cycle.Compute.linear_pow_deg, ``Cycle.Compute.linear_trace_deg, ``Cycle.Compute.integrate_deg,
  ``Cycle.Compute.numerator_deg, ``Cycle.Compute.reciprocal_deg, ``Cycle.Compute.drift_mul,
  ``Cycle.Compute.drift_X, ``Cycle.Compute.drift_deg, ``Cycle.Compute.line_X,
  ``Cycle.Compute.line_eval, ``Cycle.Compute.line_deriv, ``Cycle.Compute.line_deg,
  ``Cycle.Compute.eval_drift, ``Cycle.Compute.W_pull, ``Cycle.Compute.featureSq_ridge,
  ``Cycle.Compute.featureW_ridge, ``Cycle.Compute.featureW_eq, ``Cycle.Compute.pd_deg,
  ``Cycle.Compute.drift_apply, ``Cycle.Compute.lap_apply, ``Cycle.Compute.lap_comm,
  ``Cycle.Compute.lap_drift, ``Cycle.Compute.lap_deg, ``Cycle.Compute.lap_X,
  ``Cycle.Compute.term_zero, ``Cycle.Compute.term_succ, ``Cycle.Compute.term_drift,
  ``Cycle.Compute.term_X, ``Cycle.Compute.term_succ', ``Cycle.Compute.term_vanish,
  ``Cycle.Compute.jet_apply, ``Cycle.Compute.jet_eq, ``Cycle.Compute.heat_eq,
  ``Cycle.Compute.heat_C, ``Cycle.Compute.heat_one, ``Cycle.Compute.heat_X, ``Cycle.Compute.W_X,
  ``Cycle.Compute.W_monomial, ``Cycle.Compute.W_eq, ``Cycle.Compute.weights_moment,
  ``Cycle.Compute.weights_coeff, ``Cycle.Compute.ray_X, ``Cycle.Compute.ray_eval,
  ``Cycle.Compute.ray_deriv, ``Cycle.Compute.ray_deg, ``Cycle.Compute.pd_iter_deg,
  ``Cycle.Compute.eval_pd, ``Cycle.Compute.term_deg, ``Cycle.Compute.term_comm,
  ``Cycle.Compute.W_pd, ``Cycle.Compute.basisAt_pow, ``Cycle.Compute.interp_poly,
  ``Cycle.Compute.poly_ext, ``Cycle.Compute.quadrature, ``Cycle.Compute.coeff_dp,
  ``Cycle.Compute.dp_mul, ``Cycle.Compute.dp_neg, ``Cycle.Compute.dp_X_mul,
  ``Cycle.Compute.dp_euler, ``Cycle.Compute.coeff_resolvent, ``Cycle.Compute.dp_resolvent,
  ``Cycle.Compute.dp_traces, ``Cycle.Compute.euler_neg, ``Cycle.Compute.dp_numerator,
  ``Cycle.Compute.dp_dp_numerator, ``Cycle.Compute.numerator_alt, ``Cycle.Compute.num_pull,
  ``Cycle.Compute.core_deg, ``Cycle.Compute.num_deg, ``Cycle.Compute.den_deg,
  ``Cycle.Compute.marked_eval, ``Cycle.Compute.core_eval, ``Cycle.Compute.den_eval,
  ``Cycle.Compute.core_trace, ``Cycle.Compute.trace_num_den, ``Cycle.Compute.W_num,
  ``Cycle.Compute.mg_zero, ``Cycle.Compute.stein, ``Cycle.Compute.mgTwo_zero,
  ``Cycle.Compute.heat_X_linForm, ``Cycle.Compute.mgTwo_succ, ``Cycle.Compute.mg_succ,
  ``Cycle.Compute.mgTwo_sum, ``Cycle.Compute.mg_trace, ``Cycle.Compute.mg_reciprocal,
  ``Cycle.Compute.mg_grid, ``Cycle.Compute.pull_X, ``Cycle.Compute.eval_pull,
  ``Cycle.Compute.pull_pd, ``Cycle.Compute.pull_drift, ``Cycle.Compute.pull_drift_pow,
  ``Cycle.Compute.mirror_pair, ``Cycle.Compute.drift_five, ``Cycle.Compute.drift_left,
  ``Cycle.Compute.drift_right, ``Cycle.Compute.pull_second, ``Cycle.Compute.lap_pull,
  ``Cycle.Compute.term_pull, ``Cycle.Compute.quadPoly_eval, ``Cycle.Compute.quadPoly_deg,
  ``Cycle.Compute.quadPoly_pd, ``Cycle.Compute.ep_zero, ``Cycle.Compute.ep_succ,
  ``Cycle.Compute.ep_pd, ``Cycle.Compute.ep_deg, ``Cycle.Compute.noiseMatrix_entry,
  ``Cycle.Compute.den_expansion, ``Cycle.Compute.W_product, ``Cycle.Compute.W_den,
  ``Cycle.Compute.W_trace, ``Cycle.Compute.marked_apply, ``Cycle.Compute.marked_pd,
  ``Cycle.Compute.marked_deg, ``Cycle.Compute.marked_mul_pd, ``Cycle.Compute.marked_pow_pd,
  ``Cycle.Compute.marked_trace_pd, ``Cycle.Compute.linForm_deg, ``Cycle.Compute.linForm_eval,
  ``Cycle.Compute.linForm_pd, ``Cycle.Compute.ridge_lin, ``Cycle.Compute.ridge_decomp,
  ``Cycle.Compute.ridge_pow_succ, ``Cycle.Compute.ridge_succ, ``Cycle.Compute.coeff_euler,
  ``Cycle.Compute.euler_mul, ``Cycle.Compute.euler_one, ``Cycle.Compute.coeff_mul_range,
  ``Cycle.Compute.coeff_mul_congr, ``Cycle.Compute.ode_unique, ``Cycle.Compute.coeff_integrate_zero,
  ``Cycle.Compute.coeff_integrate_succ, ``Cycle.Compute.euler_integrate,
  ``Cycle.Compute.integrate_mul_neg, ``Cycle.Compute.coeff_traces, ``Cycle.Compute.generating,
  ``Cycle.Compute.map_integrate, ``Cycle.Compute.map_traces, ``Cycle.Compute.map_numerator,
  ``Cycle.Compute.map_reciprocal, ``Cycle.Compute.fits_diagH, ``Cycle.Compute.fits_mirror,
  ``Cycle.Compute.fits_shifted, ``Cycle.Compute.fits_W_num, ``Cycle.Compute.fits_W_den,
  ``Cycle.Compute.W_linForm, ``Cycle.Compute.drift_ep, ``Cycle.Compute.expo_coeff,
  ``Cycle.Compute.trans_coeff, ``Cycle.Compute.euler_trans, ``Cycle.Compute.expo_step,
  ``Cycle.Compute.euler_expo, ``Cycle.Compute.drift_one, ``Cycle.Compute.expo_zero,
  ``Cycle.Compute.euler_expo_trans, ``Cycle.Compute.translate, ``Cycle.Compute.Gate.weaken,
  ``Cycle.Compute.Run.extendAll, ``Cycle.Compute.fitsAll_sqrt, ``Cycle.Compute.fits_matrix,
  ``Cycle.Compute.fits_matMul, ``Cycle.Compute.fits_trace, ``Cycle.Compute.trace_table,
  ``Cycle.Compute.fitsAll_traceRec, ``Cycle.Compute.fits_traceRec]

-- GraphClustering.Cycle
private meta def auditBlock11 : Array Name := #[
  ``Cycle.positive_lengths_card_le, ``Cycle.lengths_choose_le, ``Cycle.oriented_pairing_bound,
  ``Cycle.length_cancellation, ``Cycle.trace_power, ``Cycle.diagram_factor_bound,
  ``Cycle.diagram_series, ``Cycle.diagram_series_growing, ``Cycle.residual_sum_bound,
  ``Cycle.residual_sum_growing, ``Cycle.slotDegree_apply, ``Cycle.slotPolynomial_eq,
  ``Cycle.sum_perm_slotDegree, ``Cycle.wick_poly, ``Cycle.ou_wick, ``Cycle.cycle_poly,
  ``Cycle.ou_cycle, ``Cycle.unshiftedScore_poly, ``Cycle.inverseScore_poly, ``Cycle.ou_inverseScore,
  ``Cycle.measurable_unshiftedScore, ``Cycle.integrable_unshiftedScore, ``Cycle.scoreGamma_poly,
  ``Cycle.integrable_scoreGamma, ``Cycle.abs_le_of_coordDeriv_bound,
  ``Cycle.NoisePoly.integrable_test, ``Cycle.coordDeriv_sum_noisePoly, ``Cycle.ou_sum,
  ``Cycle.coordDeriv_const_mul_noisePoly, ``Cycle.ou_const_mul, ``Cycle.hasDerivAt_He,
  ``Cycle.hasDerivAt_He_recurrence, ``Cycle.chaos_poly, ``Cycle.coordDeriv_chaos, ``Cycle.ou_chaos,
  ``Cycle.integral_ou_mul, ``Cycle.integral_scoreGamma, ``Cycle.scoreGamma_abs_error,
  ``Cycle.coordDeriv_chain, ``Cycle.integral_test_of_ou, ``Cycle.steinIdentity_of_ou,
  ``Cycle.integral_unshiftedScore_test, ``Cycle.steinIdentity_unshiftedScore,
  ``Cycle.pureScore_smooth_tv, ``Cycle.pureScore_smooth_tv_of_moments, ``Cycle.column_path_bound,
  ``Cycle.short_row_loop, ``Cycle.row_operator_bound, ``Cycle.row_loop_bound,
  ``Cycle.row_path_bound, ``Cycle.matched_string_scale, ``Cycle.excess_power_bound,
  ``Cycle.sum_perm_fibre_card, ``Cycle.partial_pair_count, ``Cycle.incomplete_pair_bound,
  ``Cycle.shifted_pairing_bound, ``Cycle.shiftConstant_nonneg, ``Cycle.slotDegree_sum,
  ``Cycle.slotDegree_product, ``Cycle.compatible_partial_match, ``Cycle.fixed_noise_bound,
  ``Cycle.fixed_variance_le, ``Cycle.fixed_variance_bound, ``Cycle.fixed_card_le,
  ``Cycle.fixed_match_count, ``Cycle.fixed_variance_decomp, ``Cycle.abs_slotWeight_le,
  ``Cycle.fixedMean_slots, ``Cycle.fixedShiftPair_slots, ``Cycle.fixed_scale_lower,
  ``Cycle.fixed_scale_bound, ``Cycle.fixed_pair_term_le, ``Cycle.fixed_shift_bound,
  ``Cycle.pureScore_smooth_tv_of_groups, ``Cycle.pureGamma_abs_error_of_sums,
  ``Cycle.pureScore_smooth_tv_of_sums, ``Cycle.measurable_comparisonGaussian,
  ``Cycle.integrable_comparisonGaussian, ``Cycle.comparisonRow_inner,
  ``Cycle.stein_comparisonGaussian, ``Cycle.linear_noise_law, ``Cycle.mean_linear_noise,
  ``Cycle.covariance_linear_noise, ``Cycle.mean_comparisonGaussian,
  ``Cycle.covariance_comparisonGaussian, ``Cycle.comparisonForm_sum_sq,
  ``Cycle.comparisonForm_nonneg, ``Cycle.comparisonGaussian_law, ``Cycle.integrable_He_shift,
  ``Cycle.integral_He_shift, ``Cycle.integrable_He_mul_He_shift,
  ``Cycle.integral_He_mul_He_shift_succ, ``Cycle.integral_He_mul_He,
  ``Cycle.integral_He_mul_He_shift, ``Cycle.gaussianReal_ibp, ``Cycle.noise_ibp,
  ``Cycle.hasDerivAt_coord, ``Cycle.noise_ibp_coord, ``Cycle.integrable_linear_noise,
  ``Cycle.measurable_linear_noise, ``Cycle.stein_linear, ``Cycle.stein_hessian_comparison,
  ``Cycle.stein_smooth_tv, ``Cycle.slotWeight_complete, ``Cycle.complete_pair_contribution,
  ``Cycle.complete_pair_weighted_sum, ``Cycle.slotWeight_inner, ``Cycle.integrable_wick,
  ``Cycle.integral_wick, ``Cycle.integrable_cycle, ``Cycle.integral_cycle, ``Cycle.cycle_mean,
  ``Cycle.sum_coeff_monomials, ``Cycle.sum_coeff_monomial_pairs, ``Cycle.joint_score_second_moment,
  ``Cycle.joint_score_second_moment_of_diagrams, ``Cycle.wick_noise_permutations,
  ``Cycle.tracePolynomial_monomials, ``Cycle.integral_cycle_mul_slots,
  ``Cycle.integral_cycle_mul_permutations, ``Cycle.weighted_cycle_noise_decomposition,
  ``Cycle.homogeneous_tracePolynomial, ``Cycle.integral_cycle_mul_noise_of_ne,
  ``Cycle.integrable_wick_mul, ``Cycle.integral_wick_mul_noise, ``Cycle.integral_wick_mul,
  ``Cycle.integrable_cycle_mul, ``Cycle.integral_cycle_mul, ``Cycle.integral_cycle_mul_noise,
  ``Cycle.trace_paths, ``Cycle.replicate_centered_sq, ``Cycle.signedResidualSum_bound,
  ``Cycle.score_second_moment_of_diagrams, ``Cycle.memLp_weightedScore,
  ``Cycle.integral_weightedScore, ``Cycle.integral_weightedScore_mul, ``Cycle.tracePolynomial_slots,
  ``Cycle.pairingSum_monomial_pairs, ``Cycle.wick_noise_monomial_pairs,
  ``Cycle.eval_tracePolynomial, ``Cycle.trace_vecMulVec_pow, ``Cycle.normalized_trace_shift,
  ``Cycle.rawPair_noise_sum, ``Cycle.variance_weightedScore, ``Cycle.completePairAt_start,
  ``Cycle.slot_induction, ``Cycle.completePair_ext, ``Cycle.card_completePair,
  ``Cycle.completePair_partner, ``Cycle.noise_uncurry, ``Cycle.noise_pair_replicates,
  ``Cycle.mean_pure_score, ``Cycle.pureScore_moment_error, ``Cycle.comparison_prefix,
  ``Cycle.comparison_self, ``Cycle.comparison_short, ``Cycle.innerTrace_range,
  ``Cycle.differenceVariance_le, ``Cycle.prefixMean_one, ``Cycle.prefixMean_lower,
  ``Cycle.prefixMean_perturb, ``Cycle.prefixMean_far, ``Cycle.prefixMean_upper,
  ``Cycle.searchListBound_tendsto, ``Cycle.search_critical_cancel, ``Cycle.search_list_product_le,
  ``Cycle.search_union_le, ``Cycle.search_single_le, ``Cycle.search_threshold_le,
  ``Cycle.search_lower_slack, ``Cycle.searchSlack_tendsto, ``Cycle.SearchTails.list_upper,
  ``Cycle.SearchTails.list_lower, ``Cycle.eventually_search_comparison,
  ``Cycle.search_prefix_maxima, ``Cycle.roundedTime_bounds, ``Cycle.searchHorizon_le,
  ``Cycle.searchError_decay, ``Cycle.searchError_majorant, ``Cycle.searchPenalty_lower,
  ``Cycle.searchPenalty_upper, ``Cycle.eventually_search_tails, ``Cycle.SearchTails.upper,
  ``Cycle.SearchTails.lower, ``Cycle.smoothLaw_set_bound, ``Cycle.smoothLaw_tv_bound,
  ``Cycle.cycle_smooth_tv, ``Cycle.coordDeriv_smoothTest_bound,
  ``Cycle.coordDeriv_twice_smoothTest_bound, ``Cycle.smoothTest_contDiff,
  ``Cycle.coordDeriv_twice_eq, ``Cycle.coordDeriv_smoothTest, ``Cycle.coordDeriv_twice_smoothTest,
  ``Cycle.smoothDensity_integral, ``Cycle.smoothTest_abs_le_one, ``Cycle.smoothLaw_real,
  ``Cycle.odd_double_factorial_le, ``Cycle.score_tail_gaussian, ``Cycle.score_tail_exponential,
  ``Cycle.score_tails_of_moments, ``Cycle.lemma22_uniform, ``Cycle.lemma22,
  ``Cycle.cycles_from_entries, ``Cycle.lemma31]

-- GraphClustering.Cycle.Compute.Run
private meta def auditBlock12 : Array Name := #[
  ``Cycle.Compute.Run.contains, ``Cycle.Compute.Run.inputs, ``Cycle.Compute.Run.const,
  ``Cycle.Compute.Run.append, ``Cycle.Compute.Run.extend]

-- GraphClustering.Cycle.Compute.Fits
private meta def auditBlock13 : Array Name := #[
  ``Cycle.Compute.Fits.input, ``Cycle.Compute.Fits.const, ``Cycle.Compute.Fits.mono,
  ``Cycle.Compute.Fits.congr, ``Cycle.Compute.Fits.weaken, ``Cycle.Compute.Fits.pair,
  ``Cycle.Compute.Fits.add, ``Cycle.Compute.Fits.sub, ``Cycle.Compute.Fits.mul,
  ``Cycle.Compute.Fits.div, ``Cycle.Compute.Fits.pow, ``Cycle.Compute.Fits.sum,
  ``Cycle.Compute.Fits.sum_univ, ``Cycle.Compute.Fits.prod]

-- GraphClustering.Cycle.Compute.FitsAll
private meta def auditBlock14 : Array Name := #[
  ``Cycle.Compute.FitsAll.mono, ``Cycle.Compute.FitsAll.congr, ``Cycle.Compute.FitsAll.get,
  ``Cycle.Compute.FitsAll.collect, ``Cycle.Compute.FitsAll.of_fits]

-- GraphClustering.Cycle.Diag
private meta def auditBlock15 : Array Name := #[
  ``Cycle.Diag.total_two_partition, ``Cycle.Diag.pure_two_total, ``Cycle.Diag.incomplete_eq,
  ``Cycle.Diag.block_diagram, ``Cycle.Diag.block_counts, ``Cycle.Diag.traces_le,
  ``Cycle.Diag.runs_le, ``Cycle.Diag.ends_true, ``Cycle.Diag.ends_false, ``Cycle.Diag.advance_even,
  ``Cycle.Diag.advance_cycle, ``Cycle.Diag.advance_cover, ``Cycle.Diag.chain_bound,
  ``Cycle.Diag.chain_component_bound, ``Cycle.Diag.long_path, ``Cycle.Diag.long_loop,
  ``Cycle.Diag.contract_path, ``Cycle.Diag.contract_loop, ``Cycle.Diag.contract_single,
  ``Cycle.Diag.contract_double, ``Cycle.Diag.contract_identity, ``Cycle.Diag.netSum_columns,
  ``Cycle.Diag.netSum_columns_bound, ``Cycle.Diag.componentCost_eq, ``Cycle.Diag.netSum_chain_bound,
  ``Cycle.Diag.total_unbroken, ``Cycle.Diag.Unbroken.comm, ``Cycle.Diag.unbroken_pair,
  ``Cycle.Diag.unbroken_partner, ``Cycle.Diag.Unbroken.partner, ``Cycle.Diag.Valid.mixed_residual,
  ``Cycle.Diag.Valid.unbroken_iff, ``Cycle.Diag.Valid.break_iff, ``Cycle.Diag.unbroken_separate,
  ``Cycle.Diag.bool_unbroken, ``Cycle.Diag.bool_unbroken_shared, ``Cycle.Diag.pieces_exist,
  ``Cycle.Diag.component_bound, ``Cycle.Diag.chainCost_eq_prod, ``Cycle.Diag.raw_le_prod,
  ``Cycle.Diag.raw_le, ``Cycle.Diag.costConstant_ge_one, ``Cycle.Diag.incidence_cost_prod,
  ``Cycle.Diag.incidence_cost_power, ``Cycle.Diag.prod_level_sqrt, ``Cycle.Diag.cost_total,
  ``Cycle.Diag.slot_cancel, ``Cycle.Diag.broken_noise_cost, ``Cycle.Diag.broken_mean_cost,
  ``Cycle.Diag.one_broken_mean, ``Cycle.Diag.two_broken_mean, ``Cycle.Diag.unbroken_mean,
  ``Cycle.Diag.row_mean_single, ``Cycle.Diag.col_mean_single, ``Cycle.Diag.fixed_slot,
  ``Cycle.Diag.moved_slot, ``Cycle.Diag.position_cost_nonneg, ``Cycle.Diag.position_cost_le,
  ``Cycle.Diag.residual_count, ``Cycle.Diag.encodeConstant_ge_one, ``Cycle.Diag.weighted_code_count,
  ``Cycle.Diag.residual_count_of_blocks, ``Cycle.Diag.Estimate.mass_bound,
  ``Cycle.Diag.Estimate.labels, ``Cycle.Diag.integrable_centeredScore_prod,
  ``Cycle.Diag.integral_centeredScore_prod, ``Cycle.Diag.wickSum_total,
  ``Cycle.Diag.fourTraceSum_diagrams, ``Cycle.Diag.gammaWeight_abs_le, ``Cycle.Diag.choices_eq,
  ``Cycle.Diag.gammaWeight_eq, ``Cycle.Diag.gammaWeight_nonneg, ``Cycle.Diag.Masks.factor,
  ``Cycle.Diag.wickSum_residual, ``Cycle.Diag.labelled_empty, ``Cycle.Diag.wickSum_mixed,
  ``Cycle.Diag.wickSum_masks, ``Cycle.Diag.Estimate.mixed, ``Cycle.Diag.Estimate.moments,
  ``Cycle.Diag.netSum_bound, ``Cycle.Diag.netSum_eq, ``Cycle.Diag.netSum_le_of_components,
  ``Cycle.Diag.Remove.factor, ``Cycle.Diag.removed_sum, ``Cycle.Diag.removed_pair,
  ``Cycle.Diag.Remove.labelled_pair, ``Cycle.Diag.constant_nonneg, ``Cycle.Diag.estimate,
  ``Cycle.Diag.total_sep, ``Cycle.Diag.total_sep_labels, ``Cycle.Diag.raw_eq_netSum,
  ``Cycle.Diag.mate_fst, ``Cycle.Diag.mate_bit, ``Cycle.Diag.mate_ne, ``Cycle.Diag.mate_inv,
  ``Cycle.Diag.mem_reps, ``Cycle.Diag.mem_reps_iff, ``Cycle.Diag.prod_reps,
  ``Cycle.Diag.prod_fixedCount_slots, ``Cycle.Diag.raw_eq_netSum_slots, ``Cycle.Diag.subsets_bound,
  ``Cycle.Diag.subsets_weighted, ``Cycle.Diag.base_nonneg, ``Cycle.Diag.sum_classes,
  ``Cycle.Diag.total_le_mass, ``Cycle.Diag.mass_estimate, ``Cycle.Diag.Bounds.zeroOffset,
  ``Cycle.Diag.Estimate.incomplete_bound, ``Cycle.Diag.fourTrace_le_mass,
  ``Cycle.Diag.Estimate.fourTrace_bound, ``Cycle.Diag.Estimate.smooth_tv, ``Cycle.Diag.Bounds.mono,
  ``Cycle.Diag.Aspect.mono, ``Cycle.Diag.Aspect.exp, ``Cycle.Diag.Hyp.bounds, ``Cycle.Diag.l1_bound,
  ``Cycle.Diag.wickPairs_empty, ``Cycle.Diag.colourProduct_card, ``Cycle.Diag.crossCount_card,
  ``Cycle.Diag.WickPair.image_mem, ``Cycle.Diag.WickPair.fixes, ``Cycle.Diag.mem_wickPairs,
  ``Cycle.Diag.wickPairs_fiber, ``Cycle.Diag.wickPairs_step, ``Cycle.Diag.colourFactor_step,
  ``Cycle.Diag.colourProduct_step]

-- GraphClustering.Cycle.Diag.Cut.Layout
private meta def auditBlock16 : Array Name := #[
  ``Cycle.Diag.Cut.Layout.predecessor, ``Cycle.Diag.Cut.Layout.positive,
  ``Cycle.Diag.Cut.Layout.card_cells, ``Cycle.Diag.Cut.Layout.read_bijective,
  ``Cycle.Diag.Cut.Layout.point_inj, ``Cycle.Diag.Cut.Layout.pairing_exists]

-- GraphClustering.Cycle.Diag.Cut.Layout.Pairing
private meta def auditBlock17 : Array Name := #[
  ``Cycle.Diag.Cut.Layout.Pairing.traces_to_moved, ``Cycle.Diag.Cut.Layout.Pairing.fixed_to_moved,
  ``Cycle.Diag.Cut.Layout.Pairing.ends_eq, ``Cycle.Diag.Cut.Layout.Pairing.fixed_card,
  ``Cycle.Diag.Cut.Layout.Pairing.moved_card, ``Cycle.Diag.Cut.Layout.Pairing.offset_lt,
  ``Cycle.Diag.Cut.Layout.Pairing.inv, ``Cycle.Diag.Cut.Layout.Pairing.fixed_at]

-- GraphClustering.Cycle.Diag.Cut
private meta def auditBlock18 : Array Name := #[
  ``Cycle.Diag.Cut.layout_exists, ``Cycle.Diag.Cut.exists_lengths, ``Cycle.Diag.Cut.turn_bit,
  ``Cycle.Diag.Cut.turn_color, ``Cycle.Diag.Cut.turn_inv, ``Cycle.Diag.Cut.broken_turn,
  ``Cycle.Diag.Cut.broken_map, ``Cycle.Diag.Cut.advance_step, ``Cycle.Diag.Cut.origin,
  ``Cycle.Diag.Cut.Run.incoming, ``Cycle.Diag.Cut.Run.outgoing, ``Cycle.Diag.Cut.Run.reverse,
  ``Cycle.Diag.Cut.Run.map, ``Cycle.Diag.Cut.Run.partner, ``Cycle.Diag.Cut.Run.unique]

-- GraphClustering.Cycle.Diag.Pieces
private meta def auditBlock19 : Array Name := #[
  ``Cycle.Diag.Pieces.entry_fixed_iff, ``Cycle.Diag.Pieces.exit_fixed_iff,
  ``Cycle.Diag.Pieces.loop_pos, ``Cycle.Diag.Pieces.long_iff_break, ``Cycle.Diag.Pieces.place_in,
  ``Cycle.Diag.Pieces.place_out, ``Cycle.Diag.Pieces.read_place,
  ``Cycle.Diag.Pieces.place_injective, ``Cycle.Diag.Pieces.place_read,
  ``Cycle.Diag.Pieces.slot_orientation_ne, ``Cycle.Diag.Pieces.place_iff,
  ``Cycle.Diag.Pieces.prod_slots, ``Cycle.Diag.Pieces.prod_representatives,
  ``Cycle.Diag.Pieces.first_iff, ``Cycle.Diag.Pieces.last_iff, ``Cycle.Diag.Pieces.prod_endpoints]

-- GraphClustering.Cycle.Diag.Encoding
private meta def auditBlock20 : Array Name := #[
  ``Cycle.Diag.Encoding.mem_codes, ``Cycle.Diag.Encoding.codes_card,
  ``Cycle.Diag.Encoding.codes_card_le, ``Cycle.Diag.Encoding.trace_budget,
  ``Cycle.Diag.Encoding.block_code_mem, ``Cycle.Diag.Encoding.covered_weight,
  ``Cycle.Diag.Encoding.mem_vectors, ``Cycle.Diag.Encoding.vectors_card,
  ``Cycle.Diag.Encoding.vectors_le_two, ``Cycle.Diag.Encoding.mem_lengths,
  ``Cycle.Diag.Encoding.Pairing.lengths_card, ``Cycle.Diag.Encoding.Pairing.card,
  ``Cycle.Diag.Encoding.mem_lower, ``Cycle.Diag.Encoding.Pairing.lower_partner,
  ``Cycle.Diag.Encoding.Pairing.low_or_high, ``Cycle.Diag.Encoding.Pairing.lower_card,
  ``Cycle.Diag.Encoding.Pairing.ext, ``Cycle.Diag.Encoding.pairing_card,
  ``Cycle.Diag.Encoding.factor_nonneg, ``Cycle.Diag.Encoding.factor_cancel,
  ``Cycle.Diag.Encoding.block_realizes, ``Cycle.Diag.Encoding.Realizes.orders,
  ``Cycle.Diag.Encoding.Fits.unique, ``Cycle.Diag.Encoding.realized_weight]

-- GraphClustering.Cycle.Diag.Expansion
private meta def auditBlock21 : Array Name := #[
  ``Cycle.Diag.Expansion.agrees_unique, ``Cycle.Diag.Expansion.valid_agrees,
  ``Cycle.Diag.Expansion.entry_count, ``Cycle.Diag.Expansion.match_iff,
  ``Cycle.Diag.Expansion.entry_product, ``Cycle.Diag.Expansion.contraction,
  ``Cycle.Diag.Expansion.fixed_order, ``Cycle.Diag.Expansion.contraction_sum,
  ``Cycle.Diag.Expansion.multiplicity_eq, ``Cycle.Diag.Expansion.coeffProduct_eq,
  ``Cycle.Diag.Expansion.sum_tags, ``Cycle.Diag.Expansion.sum_weights]

-- GraphClustering.Cycle.Diag.Marked
private meta def auditBlock22 : Array Name := #[
  ``Cycle.Diag.Marked.partner_inv, ``Cycle.Diag.Marked.partner_ne,
  ``Cycle.Diag.Marked.block_partner, ``Cycle.Diag.Marked.block_eq_iff,
  ``Cycle.Diag.Marked.Full.moved, ``Cycle.Diag.Marked.Full.valid, ``Cycle.Diag.Marked.choice_inj,
  ``Cycle.Diag.Marked.choices_le, ``Cycle.Diag.Marked.residual, ``Cycle.Diag.Marked.linkedCount_eq,
  ``Cycle.Diag.Marked.sum_pairs, ``Cycle.Diag.Marked.fits_entry, ``Cycle.Diag.Marked.occ_table,
  ``Cycle.Diag.Marked.indexed_sum, ``Cycle.Diag.Marked.markedCount_eq,
  ``Cycle.Diag.Marked.occ_total, ``Cycle.Diag.Marked.marks_eq, ``Cycle.Diag.Marked.notMem_rest,
  ``Cycle.Diag.Marked.shortened_card, ``Cycle.Diag.Marked.fits_compatible,
  ``Cycle.Diag.Marked.aligned_iff, ``Cycle.Diag.Marked.freq_rest, ``Cycle.Diag.Marked.freq_aligned,
  ``Cycle.Diag.Marked.count_aligned, ``Cycle.Diag.Marked.count_pins]

-- GraphClustering.Cycle.Diag.Masks
private meta def auditBlock23 : Array Name := #[
  ``Cycle.Diag.Masks.left_iff, ``Cycle.Diag.Masks.unique_mask, ``Cycle.Diag.Masks.total_masks]

-- GraphClustering.Cycle.Diag.Remove
private meta def auditBlock24 : Array Name := #[
  ``Cycle.Diag.Remove.left_iff, ``Cycle.Diag.Remove.card_partner, ``Cycle.Diag.Remove.card_rest,
  ``Cycle.Diag.Remove.removed_step, ``Cycle.Diag.Remove.by_partner, ``Cycle.Diag.Remove.of_factor,
  ``Cycle.Diag.Remove.separates_iff, ``Cycle.Diag.Remove.unique_partner,
  ``Cycle.Diag.Remove.split_total, ``Cycle.Diag.Remove.labelled_empty]

-- GraphClustering.Cycle.Diag.Sep
private meta def auditBlock25 : Array Name := #[
  ``Cycle.Diag.Sep.sum_maps, ``Cycle.Diag.Sep.all_iff, ``Cycle.Diag.Sep.prod_split,
  ``Cycle.Diag.Sep.sum_split, ``Cycle.Diag.Sep.push_inj, ``Cycle.Diag.Sep.mate_push,
  ``Cycle.Diag.Sep.inj_l, ``Cycle.Diag.Sep.inj_r, ``Cycle.Diag.Sep.slot_all,
  ``Cycle.Diag.Sep.combine_l, ``Cycle.Diag.Sep.combine_r, ``Cycle.Diag.Sep.combine_injective,
  ``Cycle.Diag.Sep.side_l, ``Cycle.Diag.Sep.side_r, ``Cycle.Diag.Sep.separate_combine,
  ``Cycle.Diag.Sep.mem_range_combine, ``Cycle.Diag.Sep.test_iff, ``Cycle.Diag.Sep.fixed_push,
  ``Cycle.Diag.Sep.break_push, ``Cycle.Diag.Sep.traceTest_push, ``Cycle.Diag.Sep.test_combine,
  ``Cycle.Diag.Sep.factor_push, ``Cycle.Diag.Sep.invariant_combine, ``Cycle.Diag.Sep.factor_prod,
  ``Cycle.Diag.Sep.if_mul_iff, ``Cycle.Diag.Sep.raw_combine, ``Cycle.Diag.Sep.term_combine]

-- GraphClustering.Cycle.NoisePoly
private meta def auditBlock26 : Array Name := #[
  ``Cycle.NoisePoly.pow, ``Cycle.NoisePoly.sum, ``Cycle.NoisePoly.prod, ``Cycle.NoisePoly.hermite,
  ``Cycle.NoisePoly.diff, ``Cycle.NoisePoly.memLp, ``Cycle.NoisePoly.integrable,
  ``Cycle.NoisePoly.coordMul, ``Cycle.NoisePoly.coord]

-- GraphClustering.Cycle.Shift
private meta def auditBlock27 : Array Name := #[
  ``Cycle.Shift.coefficient_bound, ``Cycle.Shift.term_match, ``Cycle.Shift.expand,
  ``Cycle.Shift.erase_zero, ``Cycle.Shift.count_card]

-- GraphClustering.Cycle.Gamma
private meta def auditBlock28 : Array Name := #[
  ``Cycle.Gamma.Term.poly, ``Cycle.Gamma.Term.coord, ``Cycle.Gamma.integral_contract,
  ``Cycle.Gamma.integral_pair, ``Cycle.Gamma.integral_two_pairs, ``Cycle.Gamma.variance_pairs,
  ``Cycle.Gamma.crossCount_step, ``Cycle.Gamma.crossCount_two,
  ``Cycle.Gamma.crossCount_four_left_zero, ``Cycle.Gamma.crossCount_four_right_zero,
  ``Cycle.Gamma.crossCount_four_force, ``Cycle.Gamma.crossCount_disconnected_le,
  ``Cycle.Gamma.disconnected_le, ``Cycle.Gamma.linkedCount_add, ``Cycle.Gamma.linkedCount_shared,
  ``Cycle.Gamma.contract_pair, ``Cycle.Gamma.contract_four, ``Cycle.Gamma.linked_eq,
  ``Cycle.Gamma.linkedCount_symm, ``Cycle.Gamma.pairCount_mark, ``Cycle.Gamma.fourCount_mark,
  ``Cycle.Gamma.linkedCount_mark, ``Cycle.Gamma.markedCount_le, ``Cycle.Gamma.marks_nonneg,
  ``Cycle.Gamma.marks_le, ``Cycle.Gamma.marks_support, ``Cycle.Gamma.sum_linked_mark,
  ``Cycle.Gamma.traceTerm_length, ``Cycle.Gamma.beforeMark_pos, ``Cycle.Gamma.weight_beforeMark,
  ``Cycle.Gamma.fourTraceSum_regroup, ``Cycle.Gamma.weightedScore_eq,
  ``Cycle.Gamma.coord_weightedScore, ``Cycle.Gamma.pureGamma_eq, ``Cycle.Gamma.variance_pureGamma,
  ``Cycle.Gamma.pureGamma_eq_zero, ``Cycle.Gamma.fourTraceSum_eq_zero]

-- GraphClustering.Cycle.Coordinate
private meta def auditBlock29 : Array Name := #[
  ``Cycle.Coordinate.covariance_value]

-- GraphClustering.Cycle.Multi
private meta def auditBlock30 : Array Name := #[
  ``Cycle.Multi.integrable_atoms, ``Cycle.Multi.integral_atoms, ``Cycle.Multi.integral_expansion,
  ``Cycle.Multi.integral_multi_cycle, ``Cycle.Multi.no_full_matching, ``Cycle.Multi.active_nonempty,
  ``Cycle.Multi.active_proper, ``Cycle.Multi.W_centered, ``Cycle.Multi.cycle_slots,
  ``Cycle.Multi.centeredCycle_sum, ``Cycle.Multi.comparisonVar_nonneg, ``Cycle.Multi.paired_bound,
  ``Cycle.Multi.grouped_bound, ``Cycle.Multi.integrable_power, ``Cycle.Multi.integrable_heProduct,
  ``Cycle.Multi.deriv_he, ``Cycle.Multi.integral_heProduct_step, ``Cycle.Multi.crossCount_step,
  ``Cycle.Multi.degree_erase, ``Cycle.Multi.labelledCount_eq, ``Cycle.Multi.entry_count,
  ``Cycle.Multi.integral_multi_cycle_labelled, ``Cycle.Multi.even_power, ``Cycle.Multi.mixed_moment,
  ``Cycle.Multi.score_moment, ``Cycle.Multi.score_moments, ``Cycle.Multi.integral_heProduct,
  ``Cycle.Multi.integrable_replicates, ``Cycle.Multi.integral_replicates,
  ``Cycle.Multi.centeredScore_sum, ``Cycle.Multi.scoreAtom_sum, ``Cycle.Multi.integral_score_power,
  ``Cycle.Multi.W_shift, ``Cycle.Multi.score_tails, ``Cycle.Multi.fluctuation,
  ``Cycle.Multi.fluctuation_growing, ``Cycle.Multi.wickSum_two, ``Cycle.Multi.regroup_two,
  ``Cycle.Multi.zeroOffset_centered, ``Cycle.Multi.double_zero, ``Cycle.Multi.wickSum_two_mixed,
  ``Cycle.Multi.regroupMixed_two]

-- GraphClustering.Cycle.ScaleData
private meta def auditBlock31 : Array Name := #[
  ``Cycle.ScaleData.critical_comparison, ``Cycle.ScaleData.accurate_of_mixed,
  ``Cycle.ScaleData.shell_of_profiles, ``Cycle.ScaleData.deficit_decay,
  ``Cycle.ScaleData.cutoff_tests, ``Cycle.ScaleData.moments_of_groups, ``Cycle.ScaleData.compVar_eq,
  ``Cycle.ScaleData.centered_eq, ``Cycle.ScaleData.center_upper, ``Cycle.ScaleData.center_lower,
  ``Cycle.ScaleData.compVar_upper, ``Cycle.ScaleData.upper_tail, ``Cycle.ScaleData.lower_tail,
  ``Cycle.ScaleData.comparison_upper, ``Cycle.ScaleData.mean_upper, ``Cycle.ScaleData.mean_lower,
  ``Cycle.ScaleData.critical_comparison_hyp, ``Cycle.ScaleData.comparisonConstant_nonneg,
  ``Cycle.ScaleData.moments_of_hyp]

-- GraphClustering.Degree
private meta def auditBlock32 : Array Name := #[
  ``Degree.degreeAverage_tail, ``Degree.degreeAverage_signed_mean, ``Degree.degreeAverage_summable,
  ``Degree.degreeAverage_unsigned_mean, ``Degree.exp_approximation, ``Degree.binomial_bias,
  ``Degree.binomial_bias_l1, ``Degree.degree_estimation_of_histogram, ``Degree.graph_degree_mass,
  ``Degree.graph_freq_mean, ``Degree.degree_fit_all, ``Degree.exists_degree_fit,
  ``Degree.first_lipschitz, ``Degree.histogram_concentration, ``Degree.first_inverse_lipschitz,
  ``Degree.rate_bounds, ``Degree.label_total, ``Degree.coin_total, ``Degree.graph_mono,
  ``Degree.graph_sum, ``Degree.graph_total, ``Degree.mean_pos, ``Degree.cg_pos, ``Degree.phi_pos,
  ``Degree.mass_pos, ``Degree.sizeMass_nonneg, ``Degree.sizeMass_pos, ``Degree.posterior_pos,
  ``Degree.posterior_sum, ``Degree.phi_hasSum, ``Degree.phi_first_hasSum,
  ``Degree.phi_second_hasSum, ``Degree.mass_hasSum, ``Degree.mass_first_hasSum,
  ``Degree.mass_second_hasSum, ``Degree.sizeMass_hasSum, ``Degree.posterior_lipschitz,
  ``Degree.paramDistance_bounds, ``Degree.degree_lipschitz, ``Degree.degree_fit,
  ``Degree.roots_summable, ``Degree.roots_lipschitz, ``Degree.freq_edge_lip, ``Degree.edgeAvg_lip,
  ``Degree.freq_tail, ``Degree.nearerFirst_measurable, ``Degree.nearerFirst_error,
  ``Degree.pair_degree_test, ``Degree.pathCoeff_bounds, ``Degree.degree_q_hasSum,
  ``Degree.profile_vertex_scale, ``Degree.profile_vertex_first,
  ``Degree.profile_vertex_ne_of_covariance_ne, ``Degree.profile_overlap_strict,
  ``Degree.vertexSeq_bounds, ``Degree.endpointSeq_bounds, ``Degree.endpoint_lipschitz,
  ``Degree.raw_lipschitz, ``Degree.profile_lipschitz, ``Degree.eliminate_congr,
  ``Degree.eliminate_expansion, ``Degree.rateProduct_ne, ``Degree.eliminate_single,
  ``Degree.vandermonde_identifiable, ``Degree.momentFactor_ne, ``Degree.decodeAvg_eq,
  ``Degree.observe_dist_le, ``Degree.profile_inverse_max, ``Degree.profile_inverse_lipschitz,
  ``Degree.avg_nonneg, ``Degree.avg_le, ``Degree.mass_mul_avg, ``Degree.avg_sq_le,
  ``Degree.vertexProduct_bounds, ``Degree.endpointProduct_bounds, ``Degree.vertexProduct_lower,
  ``Degree.endpointProduct_sq_le, ``Degree.rawProduct_hasSum, ``Degree.rawProduct_bound,
  ``Degree.rawNorm_eq, ``Degree.rawNorm_lower, ``Degree.rawNorm_pos, ``Degree.rawNorm_le,
  ``Degree.profileProduct_hasSum, ``Degree.profile_sq_hasSum, ``Degree.profile_min_le,
  ``Degree.profile_uniform_positive, ``Degree.profile_geometry]

-- GraphClustering.Early
private meta def auditBlock33 : Array Name := #[
  ``Early.cover_le, ``Early.cover_bound, ``Early.eventually_bounds, ``Early.win_bound,
  ``Early.typical_of_weights, ``Early.choose_bins, ``Early.win_meas, ``Early.captured_meas,
  ``Early.cover, ``Early.selected_detects, ``Early.test_ready, ``Early.detection_of_selected,
  ``Early.measurable_favorable, ``Early.measurable_charge, ``Early.charge_bound, ``Early.seeded_fst,
  ``Early.seeded_charge, ``Early.early_eq, ``Early.critical_below, ``Early.nonzero,
  ``Early.joint_bound, ``Early.win_mass, ``Early.seeded_map, ``Early.fail_or_success,
  ``Early.prior_mass_le, ``Early.near_match, ``Early.comparison_ready, ``Early.mesh_subset,
  ``Early.mesh_count, ``Early.mesh_cover, ``Early.admissible, ``Early.cube_close,
  ``Early.mixed_trace, ``Early.grids, ``Early.choose_near, ``Early.precision_ready,
  ``Early.accuracy, ``Early.rate_one, ``Early.term_le, ``Early.lastTerm_le, ``Early.size_le,
  ``Early.bound_le, ``Early.expense_le, ``Early.budget_zero, ``Early.rare_ready,
  ``Early.trigger_mem, ``Early.trigger_meas, ``Early.trigger_conditional, ``Early.trigger_bound,
  ``Early.with_guarantee, ``Early.cutoff_zero, ``Early.sigma_pos, ``Early.sigma_low,
  ``Early.sigma_high, ``Early.sigma_small, ``Early.cutoff_size, ``Early.last_slack,
  ``Early.lower_before, ``Early.endpoint, ``Early.left_range, ``Early.bin_exists, ``Early.entry_le,
  ``Early.max_hit, ``Early.locate]

-- GraphClustering.Empirical
private meta def auditBlock34 : Array Name := #[
  ``Empirical.power_error, ``Empirical.triangle, ``Empirical.near_exp, ``Empirical.total_error,
  ``Empirical.budget_pos, ``Empirical.pair_error, ``Empirical.phi_le_one, ``Empirical.phi_tail,
  ``Empirical.target_bound, ``Empirical.Test.bias, ``Empirical.Test.bias_pair,
  ``Empirical.unit_rate, ``Empirical.mass_tail, ``Empirical.power_at_zero,
  ``Empirical.poisson_at_zero, ``Empirical.extract, ``Empirical.extract_two,
  ``Empirical.extract_one, ``Empirical.close_mono, ``Empirical.close_abs,
  ``Empirical.centered_close, ``Empirical.degree_sum, ``Empirical.signed_degree,
  ``Empirical.signed_total, ``Empirical.base_abs, ``Empirical.pgf_approx, ``Empirical.pair_coeff,
  ``Empirical.single_coeff_of_ne, ``Empirical.single_coeff, ``Empirical.link_symm,
  ``Empirical.edge_product, ``Empirical.star_product, ``Empirical.oriented_rate,
  ``Empirical.touch_orient, ``Empirical.split_edge, ``Empirical.degree_pair, ``Empirical.pgf,
  ``Empirical.label_sum, ``Empirical.mean_link, ``Empirical.valid, ``Empirical.Regime.pos,
  ``Empirical.Regime.edge, ``Empirical.Regime.weight_nonneg, ``Empirical.Regime.prob,
  ``Empirical.Regime.joint_nonneg, ``Empirical.Regime.integrate, ``Empirical.star_expansion,
  ``Empirical.pair_prob_bound, ``Empirical.ball_bound, ``Empirical.linear_norm,
  ``Empirical.star_norm, ``Empirical.direct_norm, ``Empirical.Test.integrable_product,
  ``Empirical.Test.cov_formula, ``Empirical.Test.diagonal, ``Empirical.Test.cov_bound,
  ``Empirical.moment_bound, ``Empirical.power_rate, ``Empirical.power_le, ``Empirical.count_close,
  ``Empirical.power_close, ``Empirical.powers_good, ``Empirical.sign_rate, ``Empirical.scaled_le,
  ``Empirical.sign_sum, ``Empirical.signal_sum, ``Empirical.pass_measurable, ``Empirical.pass_bound,
  ``Empirical.pass_stats, ``Empirical.Statistics.balanced, ``Empirical.two_prod,
  ``Empirical.outside_card, ``Empirical.pair_indicator, ``Empirical.stars_average,
  ``Empirical.tail_summable, ``Empirical.tail_nonneg, ``Empirical.cost_pos,
  ``Empirical.Test.partial_integrable, ``Empirical.Test.partial_mean, ``Empirical.Test.close_iff,
  ``Empirical.Test.meas_close, ``Empirical.Test.close_bound, ``Empirical.Test.avg_bound,
  ``Empirical.Test.measurable, ``Empirical.meas_deg, ``Empirical.Test.meas_stat,
  ``Empirical.Test.stat_bound, ``Empirical.Test.stat_integrable,
  ``Empirical.Test.product_integrable, ``Empirical.Test.stat_cond, ``Empirical.Test.stat_pair,
  ``Empirical.risk_pos, ``Empirical.Test.meas_error, ``Empirical.Test.error_eq,
  ``Empirical.Test.integrable_error, ``Empirical.Test.error_square,
  ``Empirical.Test.integrable_square, ``Empirical.Test.variance, ``Empirical.Test.absolute_error]

-- GraphClustering.Few
private meta def auditBlock35 : Array Name := #[
  ``Few.density_success, ``Few.split_success, ``Few.estimator_bound, ``Few.penalty_limit,
  ``Few.mavg, ``Few.mrate, ``Few.mclose, ``Few.same_checks, ``Few.mempirical, ``Few.sampling_prob,
  ``Few.mctx, ``Few.mlat, ``Few.mobserve, ``Few.mpairPass, ``Few.mevent, ``Few.event_marginal,
  ``Few.mset, ``Few.mgate, ``Few.mapplyFinite, ``Few.minitial, ``Few.msignal_joint,
  ``Few.Process.mevent, ``Few.event_density, ``Few.Process.mloss, ``Few.mproduct, ``Few.mseries,
  ``Few.mintegral, ``Few.decay, ``Few.last_vanish, ``Few.inv_square, ``Few.upper_vanish,
  ``Few.crate, ``Few.cmass, ``Few.mult_meas, ``Few.mvertex, ``Few.mmark, ``Few.msource, ``Few.craw,
  ``Few.mnormalized, ``Few.mgraphH, ``Few.graph_weights, ``Few.graph_process, ``Few.add_exclusion,
  ``Few.lost_limit, ``Few.conditional_loss, ``Few.loss, ``Few.minside, ``Few.mcoordinates,
  ``Few.mtriple, ``Few.mtau, ``Few.mstrength, ``Few.mloading, ``Few.mloads, ``Few.Process.msamples,
  ``Few.Process.mmeans, ``Few.Process.mview, ``Few.Process.mpass, ``Few.Process.mterm,
  ``Few.Process.mfixed, ``Few.mcount, ``Few.Process.mfull, ``Few.mraw, ``Few.mvector,
  ``Few.mprofile, ``Few.noise_hyp, ``Few.noise_sum, ``Few.noise_var, ``Few.score_tail, ``Few.mcycle,
  ``Few.mscore_joint, ``Few.mclear_joint, ``Few.seed_total, ``Few.lemma9_zero, ``Few.positive,
  ``Few.choose_excess, ``Few.charge_le, ``Few.barriers, ``Few.small, ``Few.choose_weight,
  ``Few.y_range, ``Few.score_exclusion, ``Few.variable_feature, ``Few.mnu, ``Few.cdiag,
  ``Few.mgroup_gate, ``Few.matrix_process, ``Few.matrix_weights, ``Few.widen, ``Few.strong_closed,
  ``Few.length_continuous, ``Few.joint_walk, ``Few.mwalk, ``Few.lemma9_graph, ``Few.lemma9_three]

-- GraphClustering.LoadingPath
private meta def auditBlock36 : Array Name := #[
  ``LoadingPath.fisherConst_pos, ``LoadingPath.Fisher.smooth, ``LoadingPath.Fisher.first,
  ``LoadingPath.Fisher.taylor, ``LoadingPath.Fisher.inside, ``LoadingPath.Fisher.score,
  ``LoadingPath.Fisher.sqrt_step, ``LoadingPath.Fisher.square, ``LoadingPath.Fisher.curvature,
  ``LoadingPath.Fisher.point, ``LoadingPath.Fisher.abs_mean, ``LoadingPath.Fisher.mean_integral,
  ``LoadingPath.Fisher.mean_envelope, ``LoadingPath.sqrt_lipschitz, ``LoadingPath.curve,
  ``LoadingPath.Cells.scaled, ``LoadingPath.Cells.root_lip, ``LoadingPath.Cells.smooth_coeffs,
  ``LoadingPath.coeffs_inflated_nonneg, ``LoadingPath.Cells.deriv_bound,
  ``LoadingPath.obsDensity_gap, ``LoadingPath.Cells.regular, ``LoadingPath.Regular.nonneg,
  ``LoadingPath.Regular.conditional, ``LoadingPath.Regular.constant_pos,
  ``LoadingPath.Regular.hellinger, ``LoadingPath.gap_pos, ``LoadingPath.gap_formula,
  ``LoadingPath.gap_scale, ``LoadingPath.gap_sum, ``LoadingPath.gap_add, ``LoadingPath.gap_mix,
  ``LoadingPath.gap_integrable, ``LoadingPath.gap_weights, ``LoadingPath.gap_weight_bound,
  ``LoadingPath.densityMix_nonneg, ``LoadingPath.mix_measurable, ``LoadingPath.mix_integrable,
  ``LoadingPath.mix_integral, ``LoadingPath.mix_pair, ``LoadingPath.signed_mix,
  ``LoadingPath.GramControl.dominated, ``LoadingPath.GramControl.hellinger,
  ``LoadingPath.localDensity_slice, ``LoadingPath.localDensity_add, ``LoadingPath.localGap_pos,
  ``LoadingPath.localGap_meas, ``LoadingPath.localGap_slice, ``LoadingPath.localGap_int,
  ``LoadingPath.localGap_contraction, ``LoadingPath.localGap_split, ``LoadingPath.prior_pos,
  ``LoadingPath.prior_sum, ``LoadingPath.avgCost_nonneg, ``LoadingPath.centered_avg,
  ``LoadingPath.excessMass_avg, ``LoadingPath.strength_zero, ``LoadingPath.choose_inflation,
  ``LoadingPath.inflated_bound, ``LoadingPath.inflated_nonneg, ``LoadingPath.inflated_sum,
  ``LoadingPath.tilt_pos, ``LoadingPath.signKernel_nonneg, ``LoadingPath.coeff_dot,
  ``LoadingPath.dot_unit, ``LoadingPath.integral_unit, ``LoadingPath.integrable_unit,
  ``LoadingPath.mix_nonneg, ``LoadingPath.sign_dominated, ``LoadingPath.sign_continuous,
  ``LoadingPath.average_sign, ``LoadingPath.second_ge, ``LoadingPath.moment_zero,
  ``LoadingPath.moment_pos_order, ``LoadingPath.moment_one, ``LoadingPath.moment_two,
  ``LoadingPath.moment_nonneg, ``LoadingPath.moment_three, ``LoadingPath.moment_four,
  ``LoadingPath.moment_bound, ``LoadingPath.moment_next, ``LoadingPath.exponent_bound,
  ``LoadingPath.linear_sq, ``LoadingPath.normFactor_pos, ``LoadingPath.gaussian_eval,
  ``LoadingPath.gaussian_int, ``LoadingPath.linearized_integral, ``LoadingPath.sign_bound,
  ``LoadingPath.coeff_nonneg, ``LoadingPath.coeff_step, ``LoadingPath.even_coeff,
  ``LoadingPath.odd_coeff, ``LoadingPath.sum_coeff, ``LoadingPath.series_cosh,
  ``LoadingPath.series_sinh, ``LoadingPath.abs_sinh, ``LoadingPath.cosh_small,
  ``LoadingPath.sinh_small, ``LoadingPath.cosh_le, ``LoadingPath.shifted_avg,
  ``LoadingPath.avg_bound, ``LoadingPath.avg_nonneg, ``LoadingPath.linearized_eq,
  ``LoadingPath.linearized_upper, ``LoadingPath.weights_total, ``LoadingPath.weights_nonneg,
  ``LoadingPath.weights_change, ``LoadingPath.sum_change, ``LoadingPath.gram_signs,
  ``LoadingPath.gram_bound, ``LoadingPath.compact_retain, ``LoadingPath.Calibrated.inflation,
  ``LoadingPath.spKernel_cont, ``LoadingPath.gram_pair, ``LoadingPath.Inflation.control,
  ``LoadingPath.localDensity_nonneg, ``LoadingPath.obsDensity_nonneg,
  ``LoadingPath.localDensity_meas, ``LoadingPath.obsDensity_meas, ``LoadingPath.oneLaw_density,
  ``LoadingPath.gaussianMix_pos, ``LoadingPath.gaussianMix_enn, ``LoadingPath.gaussianMix_meas,
  ``LoadingPath.gaussianMix_test, ``LoadingPath.integrable_of_mass,
  ``LoadingPath.gaussianMix_integral, ``LoadingPath.gaussianMix_pair, ``LoadingPath.gaussianMix_add,
  ``LoadingPath.fair_pos, ``LoadingPath.fair_sum, ``LoadingPath.overlap_bit,
  ``LoadingPath.overlap_avg, ``LoadingPath.sparse_eventually, ``LoadingPath.Sparse.range,
  ``LoadingPath.Sparse.mass_nonneg, ``LoadingPath.mass_sum, ``LoadingPath.Sparse.ratio_nonneg,
  ``LoadingPath.Sparse.mass_ratio, ``LoadingPath.Sparse.ratio_sum,
  ``LoadingPath.Sparse.boost_nonneg, ``LoadingPath.Sparse.ratio_pair, ``LoadingPath.loading_eq,
  ``LoadingPath.loading_int, ``LoadingPath.labels_sum, ``LoadingPath.joint_sum,
  ``LoadingPath.atomMass_nonneg, ``LoadingPath.vertex_lint, ``LoadingPath.drift_cont,
  ``LoadingPath.drift_dot, ``LoadingPath.block_nonneg, ``LoadingPath.block_meas,
  ``LoadingPath.block_slice, ``LoadingPath.block_integral, ``LoadingPath.block_add,
  ``LoadingPath.trim_integrable, ``LoadingPath.block_pair, ``LoadingPath.gram_positive,
  ``LoadingPath.Sparse.reference_prob, ``LoadingPath.reference_lintegral,
  ``LoadingPath.reference_integral, ``LoadingPath.reference_weight, ``LoadingPath.graphCost_pos,
  ``LoadingPath.Sparse.spin_le, ``LoadingPath.iid_event_bound, ``LoadingPath.measurable_pack,
  ``LoadingPath.pack_preserving, ``LoadingPath.tv_tensor, ``LoadingPath.measurable_oneRead]

-- GraphClustering.LocalLaw
private meta def auditBlock37 : Array Name := #[
  ``LocalLaw.common_degree_test, ``LocalLaw.fixed_conditional_variance_delta,
  ``LocalLaw.fixed_conditional_variance, ``LocalLaw.diagonal_test, ``LocalLaw.measurable_eraseAux,
  ``LocalLaw.erase_auxiliaries, ``LocalLaw.diagonal_observable_test,
  ``LocalLaw.fixedDirection_measurable, ``LocalLaw.directionCut_ge_one,
  ``LocalLaw.fixedDirection_failure, ``LocalLaw.shiftConstant_ge_one, ``LocalLaw.fixed_shift_bound,
  ``LocalLaw.directionCut_rate, ``LocalLaw.fixedGood_measurable, ``LocalLaw.fixedGood_failure,
  ``LocalLaw.observedLaw_eq, ``LocalLaw.observedLaw_valid, ``LocalLaw.observedLaw_prob,
  ``LocalLaw.observeNetwork_entry, ``LocalLaw.network_valid, ``LocalLaw.network_prob,
  ``LocalLaw.network_graph, ``LocalLaw.different_parameters, ``LocalLaw.fixed_measurable_score,
  ``LocalLaw.fixedRule_aux, ``LocalLaw.choose_cutoff, ``LocalLaw.conditional_signal_close,
  ``LocalLaw.Aspect.real, ``LocalLaw.fixed_error, ``LocalLaw.eventually_uniform_aspect,
  ``LocalLaw.uniform_test, ``LocalLaw.disjoint_limit, ``LocalLaw.localMatrix_signal_converges,
  ``LocalLaw.localMatrix_trace_upper, ``LocalLaw.different_paths_negligible,
  ``LocalLaw.localMatrix_signal_of_atoms, ``LocalLaw.localMatrix_trace_of_atoms,
  ``LocalLaw.Converges.add, ``LocalLaw.Converges.const_mul, ``LocalLaw.converges_weighted_sum,
  ``LocalLaw.Converges.of_ae, ``LocalLaw.Converges.upper, ``LocalLaw.parallelCount_avg,
  ``LocalLaw.vertexLaw_eventually_prob, ``LocalLaw.parallelCount_converges,
  ``LocalLaw.countStat_limit, ``LocalLaw.signalStat_limit, ``LocalLaw.countStat_converges,
  ``LocalLaw.signalStat_converges, ``LocalLaw.converges_of_occurrences, ``LocalLaw.line_simple,
  ``LocalLaw.line_card, ``LocalLaw.placement_ratio, ``LocalLaw.pattern_limit,
  ``LocalLaw.single_limit, ``LocalLaw.integral_vertexLaw_eq_jointAvg, ``LocalLaw.term_integral,
  ``LocalLaw.term_mul_integral, ``LocalLaw.term_measurable, ``LocalLaw.term_integrable,
  ``LocalLaw.term_mul_integrable, ``LocalLaw.term_mul_bound, ``LocalLaw.Moments.covariance_eq,
  ``LocalLaw.Moments.admissible, ``LocalLaw.extraWeight_tendsto, ``LocalLaw.correction_tendsto,
  ``LocalLaw.occurs_scaled, ``LocalLaw.occurs_limit, ``LocalLaw.kernel_limit, ``LocalLaw.sort_rate,
  ``LocalLaw.conditional_graph, ``LocalLaw.coord_range, ``LocalLaw.degree_split,
  ``LocalLaw.occurs_iff, ``LocalLaw.outside_ne, ``LocalLaw.outside_inj, ``LocalLaw.vertex_cases,
  ``LocalLaw.sortEdge_swap, ``LocalLaw.sortEdge_eq_cases, ``LocalLaw.incident_sort,
  ``LocalLaw.pair_ne, ``LocalLaw.core_simple, ``LocalLaw.core_all, ``LocalLaw.core_eq,
  ``LocalLaw.core_star_ne, ``LocalLaw.star_inj, ``LocalLaw.coord_inj, ``LocalLaw.sum_stars,
  ``LocalLaw.occurs_exact, ``LocalLaw.present_exact, ``LocalLaw.present_bound_fixed,
  ``LocalLaw.present_bound, ``LocalLaw.sum_reindex, ``LocalLaw.sum_restrict,
  ``LocalLaw.localMatrix_symm, ``LocalLaw.atomEntry_pair, ``LocalLaw.directed_pair,
  ``LocalLaw.localMatrix_form, ``LocalLaw.localMatrix_signal, ``LocalLaw.active_count,
  ``LocalLaw.localMatrix_sparse, ``LocalLaw.localMatrix_trace, ``LocalLaw.overlap_bound,
  ``LocalLaw.different_bound, ``LocalLaw.vertexCount_le, ``LocalLaw.count_by_vertices,
  ``LocalLaw.sum_by_vertices, ``LocalLaw.pathEdge_injective, ``LocalLaw.edges_line,
  ``LocalLaw.edges_line_card, ``LocalLaw.path_prefix, ``LocalLaw.overlap_rank,
  ``LocalLaw.different_rank, ``LocalLaw.atomMass_zero, ``LocalLaw.atomSignal_zero,
  ``LocalLaw.tilt_hasSum, ``LocalLaw.tilt_pos, ``LocalLaw.tilt_nonneg, ``LocalLaw.atomMass_succ,
  ``LocalLaw.atomSignal_succ, ``LocalLaw.atomMass_eq, ``LocalLaw.atomMass_pos,
  ``LocalLaw.atomSignal_eq, ``LocalLaw.select_atoms, ``LocalLaw.atomProduct_hasSum,
  ``LocalLaw.atomSquare_hasSum, ``LocalLaw.starProb_tendsto, ``LocalLaw.starProb_comparison,
  ``LocalLaw.select_observed, ``LocalLaw.Population.observed_prob, ``LocalLaw.proposition3,
  ``LocalLaw.proposition3_uniform, ``LocalLaw.proposition3_band, ``LocalLaw.growing_observable,
  ``LocalLaw.proposition3_growing]

-- GraphClustering.GaussianOrder
private meta def auditBlock38 : Array Name := #[
  ``GaussianOrder.pull_law, ``GaussianOrder.pull_mean, ``GaussianOrder.pull_cov,
  ``GaussianOrder.pull_rectangle, ``GaussianOrder.rectangle_covariance,
  ``GaussianOrder.centered_cov, ``GaussianOrder.rectangle, ``GaussianOrder.cutoff_deriv,
  ``GaussianOrder.cutoff_antitone, ``GaussianOrder.cutoff_pos, ``GaussianOrder.cutoff_le,
  ``GaussianOrder.slope_nonpos, ``GaussianOrder.slope_bound, ``GaussianOrder.cutoff_limit,
  ``GaussianOrder.box_continuous, ``GaussianOrder.partialSlope_continuous,
  ``GaussianOrder.box_bound, ``GaussianOrder.partialSlope_bound, ``GaussianOrder.partialSlope_mono,
  ``GaussianOrder.box_limit, ``GaussianOrder.box_measurable, ``GaussianOrder.box_integrable,
  ``GaussianOrder.box_probability, ``GaussianOrder.coordinate_law, ``GaussianOrder.residual_indep,
  ``GaussianOrder.integrable_weight, ``GaussianOrder.regression, ``GaussianOrder.Ordered.joint,
  ``GaussianOrder.Ordered.rotated, ``GaussianOrder.Ordered.centered, ``GaussianOrder.Ordered.cross,
  ``GaussianOrder.Ordered.velocity_cov, ``GaussianOrder.Ordered.velocity_weight,
  ``GaussianOrder.velocity_bound, ``GaussianOrder.rotate_deriv, ``GaussianOrder.changeRate_deriv,
  ``GaussianOrder.changeRate_bound, ``GaussianOrder.Ordered.component_integrable,
  ``GaussianOrder.Ordered.deriv, ``GaussianOrder.Ordered.monotone, ``GaussianOrder.Ordered.smooth,
  ``GaussianOrder.Ordered.rectangle]

-- GraphClustering.GaussianSurvive
private meta def auditBlock39 : Array Name := #[
  ``GaussianSurvive.sample_law, ``GaussianSurvive.sample_bound, ``GaussianSurvive.compare,
  ``GaussianSurvive.marginal, ``GaussianSurvive.reindex, ``GaussianSurvive.Envelope.pair_bound,
  ``GaussianSurvive.event_meas, ``GaussianSurvive.Envelope.shift_bound, ``GaussianSurvive.upper,
  ``GaussianSurvive.shift_grid, ``GaussianSurvive.split_grid, ``GaussianSurvive.envelope_bound,
  ``GaussianSurvive.cross_after, ``GaussianSurvive.cross_cov, ``GaussianSurvive.Centered.pair_law,
  ``GaussianSurvive.add_covariance, ``GaussianSurvive.Centered.shift_law]

-- GraphClustering.GraphApprox
private meta def auditBlock40 : Array Name := #[
  ``GraphApprox.measurable_estimate, ``GraphApprox.entries_exact, ``GraphApprox.value_eq,
  ``GraphApprox.measurable_with_colors, ``GraphApprox.plan_error, ``GraphApprox.plan_entries,
  ``GraphApprox.plan_usable, ``GraphApprox.plan_detects, ``GraphApprox.plan_conditional,
  ``GraphApprox.plan_verified, ``GraphApprox.conditional_bound, ``GraphApprox.Control.accurate,
  ``GraphApprox.hyp, ``GraphApprox.prepared_of_linked, ``GraphApprox.Prepared.control_approx,
  ``GraphApprox.retain_explicit, ``GraphApprox.retain]

-- GraphClustering.GraphSample.BitPosterior
private meta def auditBlock41 : Array Name := #[
  ``GraphSample.BitPosterior.table, ``GraphSample.BitPosterior.separates,
  ``GraphSample.BitPosterior.lookup, ``GraphSample.BitPosterior.degree_le,
  ``GraphSample.BitPosterior.degree_fits, ``GraphSample.BitPosterior.pathDegree_eq,
  ``GraphSample.BitPosterior.pathDegree_le, ``GraphSample.BitPosterior.pathDegree_fits,
  ``GraphSample.BitPosterior.output_fits, ``GraphSample.BitPosterior.scalar_centered,
  ``GraphSample.BitPosterior.program, ``GraphSample.BitPosterior.keyCount_bound,
  ``GraphSample.BitPosterior.work_bound, ``GraphSample.BitPosterior.program_all,
  ``GraphSample.BitPosterior.total_bound, ``GraphSample.BitPosterior.N_eq,
  ``GraphSample.BitPosterior.N_bounds, ``GraphSample.BitPosterior.coinLaw_mass,
  ``GraphSample.BitPosterior.words_mass, ``GraphSample.BitPosterior.q_nonneg,
  ``GraphSample.BitPosterior.q_total, ``GraphSample.BitPosterior.cell_preserving,
  ``GraphSample.BitPosterior.cell_close, ``GraphSample.BitPosterior.sample_error,
  ``GraphSample.BitPosterior.encode_preserving, ``GraphSample.BitPosterior.measurable_complete,
  ``GraphSample.BitPosterior.cost_zero, ``GraphSample.BitPosterior.disagreement,
  ``GraphSample.BitPosterior.transfer, ``GraphSample.BitPosterior.bitCount_le]

-- GraphClustering.GraphInputs
private meta def auditBlock42 : Array Name := #[
  ``GraphInputs.x_bound, ``GraphInputs.u_bound, ``GraphInputs.exists_budget,
  ``GraphInputs.Linked.control, ``GraphInputs.control_eventually, ``GraphInputs.Control.accurate,
  ``GraphInputs.hyp, ``GraphInputs.fixed_of_admissible, ``GraphInputs.Fixed.mass,
  ``GraphInputs.Fixed.blend_admissible, ``GraphInputs.anchor_admissible,
  ``GraphInputs.Fixed.controlled, ``GraphInputs.Fixed.eval, ``GraphInputs.Fixed.initial_eq,
  ``GraphInputs.floorNorm_pos, ``GraphInputs.cut_between, ``GraphInputs.eligible_eventually,
  ``GraphInputs.linked_eventually, ``GraphInputs.good_law, ``GraphInputs.Linked.bounds,
  ``GraphInputs.direction_dot, ``GraphInputs.Linked.signal, ``GraphInputs.Linked.mixed,
  ``GraphInputs.Linked.moments, ``GraphInputs.norm_raw, ``GraphInputs.image_unit,
  ``GraphInputs.image_eval, ``GraphInputs.image_gap, ``GraphInputs.image_inner,
  ``GraphInputs.true_valid, ``GraphInputs.true_unit, ``GraphInputs.affinity_abs,
  ``GraphInputs.noise_small, ``GraphInputs.affinity_eventually, ``GraphInputs.initial_transport,
  ``GraphInputs.normalize_error]

-- GraphClustering.GraphPacket
private meta def auditBlock43 : Array Name := #[
  ``GraphPacket.Holds.next, ``GraphPacket.gate_op, ``GraphPacket.compile_run, ``GraphPacket.compile,
  ``GraphPacket.Guarded.pass_iff, ``GraphPacket.compile_guarded, ``GraphPacket.wire,
  ``GraphPacket.prep, ``GraphPacket.avg_fits, ``GraphPacket.raw_fits, ``GraphPacket.raw_symm,
  ``GraphPacket.scale_fits, ``GraphPacket.normalized_fits, ``GraphPacket.weighted_fits,
  ``GraphPacket.study_fits, ``GraphPacket.score_fits, ``GraphPacket.packet,
  ``GraphPacket.horizon_bound, ``GraphPacket.cost_mono, ``GraphPacket.table_exists,
  ``GraphPacket.Correct.evaluates]

-- GraphClustering.GraphRandom
private meta def auditBlock44 : Array Name := #[
  ``GraphRandom.fair_avg, ``GraphRandom.refused_avg, ``GraphRandom.allowance_zero,
  ``GraphRandom.per_copy, ``GraphRandom.choose, ``GraphRandom.transfer, ``GraphRandom.arc,
  ``GraphRandom.output_meas, ``GraphRandom.measurable_miss, ``GraphRandom.failure_eq,
  ``GraphRandom.integral_good, ``GraphRandom.averaged]

-- GraphClustering.GraphRetain
private meta def auditBlock45 : Array Name := #[
  ``GraphRetain.bounded_measurable, ``GraphRetain.walk_bounded, ``GraphRetain.radius_measurable,
  ``GraphRetain.radius_bound, ``GraphRetain.radius_norm, ``GraphRetain.walk_retain,
  ``GraphRetain.prod_retain, ``GraphRetain.iid_retain, ``GraphRetain.cost_zero,
  ``GraphRetain.retain_explicit, ``GraphRetain.retain, ``GraphRetain.radial_rate,
  ``GraphRetain.cost_rate, ``GraphRetain.retain_rate]

-- GraphClustering.GraphSearch
private meta def auditBlock46 : Array Name := #[
  ``GraphSearch.conditional_bound, ``GraphSearch.measurable_estimate,
  ``GraphSearch.measurable_observe, ``GraphSearch.measurable_sample, ``GraphSearch.observed_matrix,
  ``GraphSearch.entries_exact, ``GraphSearch.value_eq, ``GraphSearch.affinity_identity,
  ``GraphSearch.true_summable, ``GraphSearch.reverse_gap, ``GraphSearch.factor_lower,
  ``GraphSearch.cover, ``GraphSearch.count, ``GraphSearch.noise_le_scale,
  ``GraphSearch.scale_le_cutoff, ``GraphSearch.targetRate_pos, ``GraphSearch.far,
  ``GraphSearch.plan_error, ``GraphSearch.plan_entries, ``GraphSearch.plan_usable,
  ``GraphSearch.plan_detects, ``GraphSearch.plan_conditional, ``GraphSearch.plan_verified,
  ``GraphSearch.excess_root, ``GraphSearch.deficit_root, ``GraphSearch.window_bounds]

-- GraphClustering.GraphSweep
private meta def auditBlock47 : Array Name := #[
  ``GraphSweep.measurable_estimate, ``GraphSweep.measurable_with_colors, ``GraphSweep.listed,
  ``GraphSweep.plan_error, ``GraphSweep.conditional_bound, ``GraphSweep.mem_tag,
  ``GraphSweep.rows_program, ``GraphSweep.rows_length, ``GraphSweep.rows_spec,
  ``GraphSweep.mem_rows, ``GraphSweep.run_length, ``GraphSweep.sweep_size, ``GraphSweep.rows_size,
  ``GraphSweep.scanLevel_eq, ``GraphSweep.scan_eq, ``GraphSweep.level_bound,
  ``GraphSweep.scan_bound, ``GraphSweep.Evaluates.run, ``GraphSweep.program,
  ``GraphSweep.measurable_answer, ``GraphSweep.winner, ``GraphSweep.early,
  ``GraphSweep.search_bound]

-- GraphClustering.GraphSweepCost
private meta def auditBlock48 : Array Name := #[
  ``GraphSweepCost.Poly.add, ``GraphSweepCost.Poly.mul, ``GraphSweepCost.Poly.pow,
  ``GraphSweepCost.const, ``GraphSweepCost.rows, ``GraphSweepCost.cols, ``GraphSweepCost.raw_poly,
  ``GraphSweepCost.packet_poly, ``GraphSweepCost.polynomial, ``GraphSweepCost.program,
  ``GraphSweepCost.full, ``GraphSweepCost.build]

-- GraphClustering.Inference
private meta def auditBlock49 : Array Name := #[
  ``Inference.prob_sample, ``Inference.prob_law, ``Inference.mlaw, ``Inference.best_bound,
  ``Inference.Classes.graph_bound, ``Inference.Classes.boundary, ``Inference.Classes.interior,
  ``Inference.boundary_best, ``Inference.boundary_ae, ``Inference.all_tolerances,
  ``Inference.necessary, ``Inference.count_region, ``Inference.diagonal_zero, ``Inference.ae_zero,
  ``Inference.ae_inconsistent, ``Inference.empty_best, ``Inference.penalty_zero,
  ``Inference.chance_le, ``Inference.chance_one, ``Inference.chance_meas,
  ``Inference.small_tolerance, ``Inference.best_vanish, ``Inference.group_data,
  ``Inference.graph_data, ``Inference.graph_necessity, ``Inference.group_necessity,
  ``Inference.Shared.same, ``Inference.Shared.atLevel, ``Inference.theorem2_ii_at,
  ``Inference.theorem2_ii, ``Inference.at_one, ``Inference.shared, ``Inference.target_ae,
  ``Inference.prior_kernel, ``Inference.best_target]

-- GraphClustering.Interval
private meta def auditBlock50 : Array Name := #[
  ``Interval.cover, ``Interval.amount_zero, ``Interval.amount_pos, ``Interval.Prior.mass,
  ``Interval.integrated, ``Interval.region, ``Interval.in_cube, ``Interval.coord_bound,
  ``Interval.Region.prior, ``Interval.Region.center, ``Interval.Region.inside_mem,
  ``Interval.Region.base_eq, ``Interval.interval_estimate, ``Interval.likelihood_estimate,
  ``Interval.Family.measurable, ``Interval.Family.estimate, ``Interval.Family.dominated,
  ``Interval.Family.integrate, ``Interval.Family.further, ``Interval.valid, ``Interval.size,
  ``Interval.density_bound, ``Interval.DensityBound.strip, ``Interval.MatrixPrior.prior,
  ``Interval.lemma15_three, ``Interval.Region.limits, ``Interval.Limits.range,
  ``Interval.Limits.pair, ``Interval.price_pos, ``Interval.shell_zero, ``Interval.locate,
  ``Interval.priced, ``Interval.s_nonneg, ``Interval.term_pos, ``Interval.last_pos,
  ``Interval.exp_s, ``Interval.spacing_exp, ``Interval.amount_eq, ``Interval.shell_charge,
  ``Interval.last_charge, ``Interval.charge, ``Interval.measurable_bin, ``Interval.bin_close,
  ``Interval.Dominated.square, ``Interval.sum_bound, ``Interval.dominated_likelihood,
  ``Interval.lift_product, ``Interval.interval_random, ``Interval.multiplier_pos,
  ``Interval.Region.eta, ``Interval.Region.signal, ``Interval.Region.target,
  ``Interval.Region.triples, ``Interval.Region.profile, ``Interval.Region.loads,
  ``Interval.Region.sign, ``Interval.Region.graph_bound, ``Interval.lemma15_graph]

-- GraphClustering.Reflection
private meta def auditBlock51 : Array Name := #[
  ``Reflection.early_probability, ``Reflection.lemma10, ``Reflection.wedge_meas,
  ``Reflection.comparison, ``Reflection.compare_normal, ``Reflection.positive_increment,
  ``Reflection.forward, ``Reflection.brownian_max, ``Reflection.reversed_end,
  ``Reflection.reversed_indep, ``Reflection.backward, ``Reflection.back_max,
  ``Reflection.folded_null, ``Reflection.diff_law, ``Reflection.diff_null, ``Reflection.no_atom,
  ``Reflection.continuous_cdf, ``Reflection.difference_continuous, ``Reflection.measure_limit,
  ``Reflection.first_meas, ``Reflection.cross_meas, ``Reflection.higher_meas, ``Reflection.hit_meas,
  ``Reflection.Segment.balance, ``Reflection.Segment.grid, ``Reflection.Segment.reflect,
  ``Reflection.scale, ``Reflection.folded_restrict, ``Reflection.folded_plane,
  ``Reflection.First.unique, ``Reflection.crossed, ``Reflection.detect, ``Reflection.higher_limit,
  ``Reflection.peak_indep, ``Reflection.peak_joint, ``Reflection.maximum_change,
  ``Reflection.back_maximum, ``Reflection.later_maximum, ``Reflection.centered_maxima,
  ``Reflection.node_cast, ``Reflection.node_mono, ``Reflection.node_lt, ``Reflection.node_prev,
  ``Reflection.mesh_approx, ``Reflection.symmetry, ``Reflection.gaussian_fair,
  ``Reflection.folded_tail, ``Reflection.Segment.law, ``Reflection.maximum_spec,
  ``Reflection.point_le, ``Reflection.snap_meas, ``Reflection.maximum_eq, ``Reflection.peak_eq,
  ``Reflection.peak_meas, ``Reflection.steps_small, ``Reflection.radial_density,
  ``Reflection.in_quadrant, ``Reflection.measurable_radial, ``Reflection.sector_apply,
  ``Reflection.angle_integral, ``Reflection.sector_mass, ``Reflection.sector_probability]

-- GraphClustering.TrialSearch
private meta def auditBlock52 : Array Name := #[
  ``TrialSearch.Plan.Valid.probability, ``TrialSearch.Plan.returned_measurable,
  ``TrialSearch.Plan.Valid.returns, ``TrialSearch.Plan.Valid.selection,
  ``TrialSearch.measurable_accepts, ``TrialSearch.block_card, ``TrialSearch.block_valid,
  ``TrialSearch.preceding, ``TrialSearch.one_drift, ``TrialSearch.close_before,
  ``TrialSearch.large_block, ``TrialSearch.far_reject, ``TrialSearch.near_accept,
  ``TrialSearch.accounting, ``TrialSearch.wrong_bound, ``TrialSearch.success_measurable,
  ``TrialSearch.wrong_measurable, ``TrialSearch.fixed_bound, ``TrialSearch.Window.calibrated,
  ``TrialSearch.Window.rates, ``TrialSearch.config_good, ``TrialSearch.noisy_trial,
  ``TrialSearch.mem_order, ``TrialSearch.sorted_order, ``TrialSearch.first_slot,
  ``TrialSearch.measurable_find, ``TrialSearch.measurable_scan, ``TrialSearch.measurable_report,
  ``TrialSearch.measurable_event, ``TrialSearch.measurable_estimator, ``TrialSearch.graph_ready,
  ``TrialSearch.raw_one, ``TrialSearch.color_screen, ``TrialSearch.color_square,
  ``TrialSearch.color_moments, ``TrialSearch.control_matrix, ``TrialSearch.scaled_strength,
  ``TrialSearch.MatrixControl.rate, ``TrialSearch.MatrixControl.inputs,
  ``TrialSearch.ready_of_common, ``TrialSearch.keep.valid, ``TrialSearch.grid_near,
  ``TrialSearch.gap_affinity, ``TrialSearch.factor_pos, ``TrialSearch.factor_sq,
  ``TrialSearch.mass_pos, ``TrialSearch.floorVar_pos, ``TrialSearch.cap_pos, ``TrialSearch.mdelta,
  ``TrialSearch.delta_cost, ``TrialSearch.delta_tail, ``TrialSearch.uniform_intervals,
  ``TrialSearch.signed_error, ``TrialSearch.tilt_square, ``TrialSearch.gaussian_envelope,
  ``TrialSearch.quadratic_bound, ``TrialSearch.constant_bound, ``TrialSearch.tilt_coeff,
  ``TrialSearch.run_moment, ``TrialSearch.config_exists, ``TrialSearch.width_bounds,
  ``TrialSearch.Window.npos, ``TrialSearch.Window.bounds, ``TrialSearch.Window.tol,
  ``TrialSearch.Window.scaled, ``TrialSearch.Plan.measurable,
  ``TrialSearch.Plan.verified_measurable, ``TrialSearch.Plan.finite_bound,
  ``TrialSearch.plan_exists, ``TrialSearch.excursion, ``TrialSearch.X_sq, ``TrialSearch.scaled_iff,
  ``TrialSearch.active_live, ``TrialSearch.delta_controls, ``TrialSearch.aggregate,
  ``TrialSearch.contract, ``TrialSearch.grow, ``TrialSearch.prefactor, ``TrialSearch.cost_bound,
  ``TrialSearch.fourth_bound, ``TrialSearch.scale_bound, ``TrialSearch.mesh_bound,
  ``TrialSearch.noise_bounds, ``TrialSearch.rates, ``TrialSearch.level_sqrt_upper,
  ``TrialSearch.small_coefficient, ``TrialSearch.far_of_gap, ``TrialSearch.near_of_gap,
  ``TrialSearch.covariance_rate, ``TrialSearch.risk_rate, ``TrialSearch.excess_return,
  ``TrialSearch.excess_abstain, ``TrialSearch.above_lower, ``TrialSearch.rho_scaled,
  ``TrialSearch.risk_scale, ``TrialSearch.clipped_mse, ``TrialSearch.measurable_attenuated,
  ``TrialSearch.measurable_complete, ``TrialSearch.measurable_display, ``TrialSearch.complete_le,
  ``TrialSearch.transfer, ``TrialSearch.Plan.factor_pos, ``TrialSearch.Plan.clipped,
  ``TrialSearch.Plan.abstain, ``TrialSearch.Plan.Valid.covariance, ``TrialSearch.Plan.Valid.risk,
  ``TrialSearch.Plan.Valid.uniform_risk, ``TrialSearch.Plan.Valid.steps_le,
  ``TrialSearch.statistical, ``TrialSearch.level_bounds, ``TrialSearch.level_mono,
  ``TrialSearch.level_last, ``TrialSearch.level_zero, ``TrialSearch.crossing,
  ``TrialSearch.exponents_nonempty, ``TrialSearch.power_le, ``TrialSearch.dyadic_pos,
  ``TrialSearch.dyadic_le_one, ``TrialSearch.budget_bounds, ``TrialSearch.dyadic_budget,
  ``TrialSearch.dyadic_maximal, ``TrialSearch.dyadic_bounds, ``TrialSearch.dyadic_zero,
  ``TrialSearch.dyadic_growth, ``TrialSearch.gaussian_mix, ``TrialSearch.attenuated_preserving,
  ``TrialSearch.attenuated_sub_spike, ``TrialSearch.trial_preserving, ``TrialSearch.miss_le,
  ``TrialSearch.single_slot, ``TrialSearch.all_slots, ``TrialSearch.earliest,
  ``TrialSearch.start_measurable, ``TrialSearch.start_unit, ``TrialSearch.normalized_law,
  ``TrialSearch.radial_small, ``TrialSearch.linear_small, ``TrialSearch.start_small,
  ``TrialSearch.tight_tail, ``TrialSearch.noise_window, ``TrialSearch.mild_tail,
  ``TrialSearch.charge_bound, ``TrialSearch.accurate_tail]

-- GraphClustering.Path.Approx
private meta def auditBlock53 : Array Name := #[
  ``Path.Approx.lemma18_algorithm_true, ``Path.Approx.lemma18_algorithm_fitted,
  ``Path.Approx.lemma18_algorithm_grid, ``Path.Approx.bounds_eventually, ``Path.Approx.transfer,
  ``Path.Approx.near_of_accurate, ``Path.Approx.sqrt_le_nat, ``Path.Approx.Near.mixed,
  ``Path.Approx.trace_fourth, ``Path.Approx.Near.fourth, ``Path.Approx.length_col,
  ``Path.Approx.dot_bound, ``Path.Approx.Near.mulVec, ``Path.Approx.Near.length_sub,
  ``Path.Approx.Near.form, ``Path.Approx.Near.signal, ``Path.Approx.small_eventually,
  ``Path.Approx.raw_symm, ``Path.Approx.norm_eq, ``Path.Approx.norm_trace, ``Path.Approx.raw_error,
  ``Path.Approx.norm_factor, ``Path.Approx.normalized_cancel, ``Path.Approx.normalized_norm,
  ``Path.Approx.normalized_error, ``Path.Approx.bounded_raw_error,
  ``Path.Approx.normalization_difference, ``Path.Approx.stable, ``Path.Approx.moments_stable]

-- GraphClustering.Path.Raw
private meta def auditBlock54 : Array Name := #[
  ``Path.Raw.lemma18_bits_true, ``Path.Raw.lemma18_bits_fitted, ``Path.Raw.lemma18_bits_grid,
  ``Path.Raw.same_data, ``Path.Raw.success_of_guarantee, ``Path.Raw.histogram_size,
  ``Path.Raw.histogram_mem, ``Path.Raw.freq_fits, ``Path.Raw.fit_lookup, ``Path.Raw.fit_registers,
  ``Path.Raw.auxiliary_fits, ``Path.Raw.centered_fits, ``Path.Raw.center_registers,
  ``Path.Raw.center_poly, ``Path.Raw.full_cost, ``Path.Raw.raw_prob, ``Path.Raw.augment_preserving,
  ``Path.Raw.encode_preserving, ``Path.Raw.measurable_generate, ``Path.Raw.round_error]

-- GraphClustering.Likelihood
private meta def auditBlock55 : Array Name := #[
  ``Likelihood.lemma25_recovery, ``Likelihood.excluded, ``Likelihood.mixed_at, ``Likelihood.lemma25,
  ``Likelihood.radius_pos, ``Likelihood.tolerance_pos, ``Likelihood.tolerance_le,
  ``Likelihood.eventually_size, ``Likelihood.radial_error, ``Likelihood.mevent,
  ``Likelihood.restricted_initial, ``Likelihood.initial_error, ``Likelihood.Size.prob,
  ``Likelihood.event_prob, ``Likelihood.constant_bounds, ``Likelihood.decay_gain,
  ``Likelihood.density25, ``Likelihood.pair_bounds, ``Likelihood.graph_weight,
  ``Likelihood.vertex_int, ``Likelihood.mjoint_term, ``Likelihood.draw_int,
  ``Likelihood.sizeCost_pos, ``Likelihood.guarantee, ``Likelihood.comparison,
  ``Likelihood.unit_valid, ``Likelihood.unit_angle, ``Likelihood.mult_finite,
  ``Likelihood.integrated_eq, ``Likelihood.integrated_le, ``Likelihood.massAt_zero,
  ``Likelihood.massAt_bound, ``Likelihood.post_int, ``Likelihood.pairPost_int,
  ``Likelihood.shared_swap, ``Likelihood.mpacked, ``Likelihood.mpost, ``Likelihood.mjoint,
  ``Likelihood.mmassAt, ``Likelihood.angle_density, ``Likelihood.mangleDensity,
  ``Likelihood.mtrueTest, ``Likelihood.term_shift, ``Likelihood.observation_law,
  ``Likelihood.probability_retained, ``Likelihood.observation_test, ``Likelihood.good_one,
  ``Likelihood.both_valid, ``Likelihood.mtermOne, ``Likelihood.mL, ``Likelihood.factor_at,
  ``Likelihood.product_integral, ``Likelihood.margin_pos, ``Likelihood.population_range,
  ``Likelihood.population_box, ``Likelihood.weight_one, ``Likelihood.mextend, ``Likelihood.base_int,
  ``Likelihood.base_product, ``Likelihood.base_same, ``Likelihood.base_observation,
  ``Likelihood.base_mass, ``Likelihood.inner_eq, ``Likelihood.msignal, ``Likelihood.rescale,
  ``Likelihood.contribution_range, ``Likelihood.separation, ``Likelihood.inflation_le,
  ``Likelihood.gain_bound, ``Likelihood.mlatentPair, ``Likelihood.massAt_packed,
  ``Likelihood.mass_integral, ``Likelihood.mradial, ``Likelihood.mkeep, ``Likelihood.mterm,
  ``Likelihood.mintegrand]

-- GraphClustering.Three
private meta def auditBlock56 : Array Name := #[
  ``Three.Sizing.slack, ``Three.exponent_bound, ``Three.density28, ``Three.pair_bounds,
  ``Three.guarantee_of_sizing, ``Three.lemma28, ``Three.mdeviation, ``Three.deviation_mgf,
  ``Three.deviation_tail, ``Three.margin_positive, ``Three.margin_cost, ``Three.weighted_error,
  ``Three.x_size, ``Three.dot_signal, ``Three.form_bounds, ``Three.Radial.compare, ``Three.mag_sq,
  ``Three.dot_sq, ``Three.mag_lower, ``Three.Law.calibration, ``Three.Law.strength,
  ``Three.Law.profile, ``Three.Law.normed, ``Three.Law.range, ``Three.dot_gap, ``Three.gap_bound,
  ``Three.Rows.split, ``Three.Rows.average, ``Three.mM, ``Three.mkernelAt, ``Three.mproductWeight,
  ``Three.angle_density, ``Three.product_kernel, ``Three.unit_angle, ``Three.weight_bound,
  ``Three.block_eq, ``Three.mkeep, ``Three.norm_dev, ``Three.drop_row, ``Three.drop_bound,
  ``Three.keep_prob, ``Three.Radial.size, ``Three.Radial.sq, ``Three.mjointTest, ``Three.mterm,
  ``Three.mL, ``Three.mix_swap, ``Three.term_shift, ``Three.observation_law, ``Three.factor_at,
  ``Three.triple_swap, ``Three.product_integral, ``Three.mean_pair, ``Three.tilt_sq,
  ``Three.radial_factor, ``Three.Radial.two, ``Three.tilt_bound, ``Three.conditional_exp,
  ``Three.diag_apply, ``Three.diag_sym, ``Three.diag_tr, ``Three.diag_mul, ``Three.diag_pow,
  ``Three.diag_size, ``Three.trace_pair, ``Three.trace_normal, ``Three.fourth_bound,
  ``Three.weight_size, ``Three.row_law, ``Three.scale_sq, ``Three.scale_cross, ``Three.signal_cross]

-- GraphClustering.Spike
private meta def auditBlock57 : Array Name := #[
  ``Spike.simultaneous, ``Spike.lemma30, ``Spike.margin_shift, ``Spike.cross_eq,
  ``Spike.truncated_eq, ``Spike.truncated_le, ``Spike.truncated_measurable, ``Spike.truncated_flip,
  ``Spike.cross_flip_prob, ``Spike.signs_small, ``Spike.unitSequence_dense,
  ``Spike.exists_near_unit, ``Spike.nearIndex_measurable, ``Spike.direction_measurable,
  ``Spike.direction_unit, ``Spike.direction_max, ``Spike.controlled_measurable,
  ``Spike.event_measurable, ``Spike.gaussian_column_norm, ``Spike.event_bound,
  ``Spike.event_overlap, ``Spike.prob_union, ``Spike.prob_finite, ``Spike.prob_sections,
  ``Spike.expose_column, ``Spike.expose_row, ``Spike.flip_cont, ``Spike.flip_law, ``Spike.flip_norm,
  ``Spike.flip_left, ``Spike.flip_projected, ``Spike.trace_square_le,
  ``Spike.gaussian_quadratic_exp, ``Spike.gaussian_decay, ``Spike.gaussian_quadratic_tail,
  ``Spike.gaussian_linear_tail, ``Spike.gaussian_norm_tail, ``Spike.gaussian_shifted_tail,
  ``Spike.tuning_exists, ``Spike.top_iff, ``Spike.comparison_tail, ``Spike.scaled_bad,
  ``Spike.noise_error, ``Spike.weighted_noise_tail, ``Spike.covariance_order,
  ``Spike.diagonal_equality, ``Spike.enlarged_tail, ``Spike.high_open, ``Spike.finite_tail,
  ``Spike.mixed_cs, ``Spike.gaussian_budget, ``Spike.standard_pair, ``Spike.linear_gauss,
  ``Spike.linear_mean, ``Spike.linear_cross, ``Spike.pair_event, ``Spike.pair_comparison,
  ``Spike.pair_event_measurable, ``Spike.pair_tail, ``Spike.compact_cover_real,
  ``Spike.op_norm_test, ``Spike.op_norm_compare, ``Spike.choice_exists, ``Spike.shift_rank,
  ``Spike.amplitude_sq, ``Spike.budget, ``Spike.projected_bound, ``Spike.rows_bound,
  ``Spike.column_bound, ``Spike.margin_measurable, ``Spike.exposed_measurable,
  ``Spike.exposed_margin, ``Spike.uniform_margin, ``Spike.success_measurable,
  ``Spike.success_overlap, ``Spike.success_uniform, ``Spike.cosine_pos, ``Spike.all_maximizers,
  ``Spike.direction_uniform, ``Spike.trace_eq, ``Spike.trace_omitRow, ``Spike.left_diag,
  ``Spike.left_offdiag, ``Spike.outlier, ``Spike.near_maximizer, ``Spike.omitRow_norm,
  ``Spike.omitRow_sq, ``Spike.resolvent_unit, ``Spike.left_apply, ``Spike.left_cancel,
  ``Spike.right_apply, ``Spike.right_cancel, ``Spike.left_bound, ``Spike.left_norm,
  ``Spike.right_norm, ``Spike.left_pos, ``Spike.left_sym, ``Spike.right_sym, ``Spike.adjoint_left,
  ``Spike.inner_measurable, ``Spike.abs_measurable, ``Spike.quadBad_measurable,
  ``Spike.linBad_measurable, ``Spike.rowScale_bounds, ``Spike.quad_risk, ``Spike.lin_risk,
  ``Spike.erase_small, ``Spike.perpendicular_apply, ``Spike.single_frame, ``Spike.omitRow_cont,
  ``Spike.omitRow_other, ``Spike.omitRow_twice, ``Spike.left_measurable, ``Spike.right_measurable,
  ``Spike.inner_op_unit, ``Spike.tr_perpendicular, ``Spike.rowOperator_measurable,
  ``Spike.rowOperator_sym, ``Spike.rowOperator_norm, ``Spike.rowOperator_trace,
  ``Spike.rowLinear_measurable, ``Spike.rowLinear_norm, ``Spike.sign_bound, ``Spike.sym_measurable,
  ``Spike.coordinate_norm_le, ``Spike.coordinate_diff, ``Spike.root_sq_sub, ``Spike.root_difference,
  ``Spike.spectral_le, ``Spike.spectral_measurable, ``Spike.positive_measurable,
  ``Spike.root_measurable, ``Spike.tangentCost_nonneg, ``Spike.traceCost_nonneg,
  ``Spike.entryCost_nonneg, ``Spike.small_exists, ``Spike.support_line, ``Spike.entry_tangent,
  ``Spike.diagonal_spectral, ``Spike.positive_spec, ``Spike.positive_le, ``Spike.positive_form,
  ``Spike.positive_second]

-- GraphClustering.LocalLaw.AtomSeries
private meta def auditBlock58 : Array Name := #[
  ``LocalLaw.AtomSeries.degreeIndex_injective, ``LocalLaw.AtomSeries.placeEndpoints_zero,
  ``LocalLaw.AtomSeries.placeEndpoints_last, ``LocalLaw.AtomSeries.placeEndpoints_inner,
  ``LocalLaw.AtomSeries.hasSum_atoms]

-- GraphClustering.MatrixGeo
private meta def auditBlock59 : Array Name := #[
  ``MatrixGeo.mag_nonneg, ``MatrixGeo.mag_le, ``MatrixGeo.coordinate_le, ``MatrixGeo.mag_upper,
  ``MatrixGeo.strength_lower, ``MatrixGeo.strength_half, ``MatrixGeo.gap_nonneg,
  ``MatrixGeo.gap_symm, ``MatrixGeo.strength_profile, ``MatrixGeo.q_profile,
  ``MatrixGeo.inverse_lipschitz, ``MatrixGeo.target_lipschitz, ``MatrixGeo.profile_lipschitz,
  ``MatrixGeo.vertical_lipschitz, ``MatrixGeo.plane_radius, ``MatrixGeo.plane_distance,
  ``MatrixGeo.circle, ``MatrixGeo.dot_variance_lower, ``MatrixGeo.dot_lower,
  ``MatrixGeo.variances_interior, ``MatrixGeo.variances_norm, ``MatrixGeo.point_target,
  ``MatrixGeo.point_vertical, ``MatrixGeo.clip_le, ``MatrixGeo.clip_eq, ``MatrixGeo.clip_continuous,
  ``MatrixGeo.arcHeight_le, ``MatrixGeo.arc_radius, ``MatrixGeo.arc_known,
  ``MatrixGeo.arc_measurable, ``MatrixGeo.rectangle_measurable, ``MatrixGeo.arc_target,
  ``MatrixGeo.rectangle_target, ``MatrixGeo.rectangle_vertical, ``MatrixGeo.arc_interior,
  ``MatrixGeo.rectangle_interior, ``MatrixGeo.sector_slope, ``MatrixGeo.arc_slope,
  ``MatrixGeo.arc_lipschitz, ``MatrixGeo.rectangle_lipschitz, ``MatrixGeo.square_sizes,
  ``MatrixGeo.square_side, ``MatrixGeo.count_necessary, ``MatrixGeo.known_count_necessary,
  ``MatrixGeo.unknown_count_necessary, ``MatrixGeo.tolerance_majorant, ``MatrixGeo.view_kernel,
  ``MatrixGeo.best_vanishes, ``MatrixGeo.sequence_vanishes, ``MatrixGeo.ae_failure,
  ``MatrixGeo.necessary, ``MatrixGeo.necessity_known, ``MatrixGeo.necessity_unknown,
  ``MatrixGeo.failure_of_necessary, ``MatrixGeo.proposition6_lower, ``MatrixGeo.mag_symm,
  ``MatrixGeo.mag_self, ``MatrixGeo.exists_max_packing, ``MatrixGeo.MaxPacking.maximal,
  ``MatrixGeo.MaxPacking.cover, ``MatrixGeo.net_unknown, ``MatrixGeo.net_maximum,
  ``MatrixGeo.net_admissible, ``MatrixGeo.net_cover, ``MatrixGeo.net_separated,
  ``MatrixGeo.net_count, ``MatrixGeo.net_card, ``MatrixGeo.eq_of_gap_zero,
  ``MatrixGeo.profile_injective, ``MatrixGeo.flat_strength, ``MatrixGeo.strength_one,
  ``MatrixGeo.net_degenerate, ``MatrixGeo.net_list, ``MatrixGeo.spacing_pos,
  ``MatrixGeo.spacing_le_one, ``MatrixGeo.proposition6_lists, ``MatrixGeo.candidates_unknown,
  ``MatrixGeo.candidates_card, ``MatrixGeo.candidates_cover, ``MatrixGeo.candidates_count,
  ``MatrixGeo.profile_inverse, ``MatrixGeo.circle_radius, ``MatrixGeo.net_nonempty_iff,
  ``MatrixGeo.Packing.subset, ``MatrixGeo.Packing.eq_of_close, ``MatrixGeo.ball_diameter,
  ``MatrixGeo.bins_le, ``MatrixGeo.bin_mem, ``MatrixGeo.bin_close, ``MatrixGeo.coordinate_window,
  ``MatrixGeo.same_side_slope, ``MatrixGeo.projected_le, ``MatrixGeo.sector_close,
  ``MatrixGeo.Packing.circle_count, ``MatrixGeo.Packing.plane_count,
  ``MatrixGeo.Packing.local_bound, ``MatrixGeo.Packing.profile_ball,
  ``MatrixGeo.Packing.variance_ball, ``MatrixGeo.Packing.card_le, ``MatrixGeo.slice_mem,
  ``MatrixGeo.slice_clip, ``MatrixGeo.slice_le, ``MatrixGeo.arc_map, ``MatrixGeo.rectangle_map,
  ``MatrixGeo.arc_target_measurable, ``MatrixGeo.rectangle_target_measurable,
  ``MatrixGeo.slice_strip, ``MatrixGeo.strip_width, ``MatrixGeo.restricted_target,
  ``MatrixGeo.arc_volume, ``MatrixGeo.rectangle_volume, ``MatrixGeo.prior_known,
  ``MatrixGeo.prior_unknown]

-- GraphClustering.MatrixInputs
private meta def auditBlock60 : Array Name := #[
  ``MatrixInputs.constant_lower, ``MatrixInputs.constant_one, ``MatrixInputs.constant_aspect,
  ``MatrixInputs.constant_size, ``MatrixInputs.valid_of_good, ``MatrixInputs.Valid.hyp,
  ``MatrixInputs.Valid.prefix_hyp, ``MatrixInputs.Valid.level_bound, ``MatrixInputs.appendixH_step1,
  ``MatrixInputs.valid_transfer, ``MatrixInputs.Valid.near, ``MatrixInputs.weight_diagonal,
  ``MatrixInputs.weight_symm, ``MatrixInputs.weight_two, ``MatrixInputs.weight_four,
  ``MatrixInputs.weight_mixed, ``MatrixInputs.normalized_mixed, ``MatrixInputs.normalized_self,
  ``MatrixInputs.coordinate_level, ``MatrixInputs.coordinate_offset, ``MatrixInputs.level_nonneg,
  ``MatrixInputs.level_measurable, ``MatrixInputs.direction_sq, ``MatrixInputs.form_profile,
  ``MatrixInputs.level_profile, ``MatrixInputs.level_upper, ``MatrixInputs.coordinate_hyp,
  ``MatrixInputs.coordinate_comparison, ``MatrixInputs.group_probability,
  ``MatrixInputs.source_probability, ``MatrixInputs.measurable_single,
  ``MatrixInputs.measurable_good, ``MatrixInputs.scale_small, ``MatrixInputs.threshold_pos,
  ``MatrixInputs.threshold_size, ``MatrixInputs.threshold_ratio, ``MatrixInputs.single_bound,
  ``MatrixInputs.failure_bound, ``MatrixInputs.threshold_tendsto, ``MatrixInputs.cost_zero,
  ``MatrixInputs.uniform_failure, ``MatrixInputs.success_lower, ``MatrixInputs.high_probability,
  ``MatrixInputs.single_keep, ``MatrixInputs.single_radial, ``MatrixInputs.single_block,
  ``MatrixInputs.scaleData_level, ``MatrixInputs.scaleData_trace, ``MatrixInputs.accurate,
  ``MatrixInputs.measurable_candidateScore, ``MatrixInputs.candidateScore_eq,
  ``MatrixInputs.through_le, ``MatrixInputs.pure_hyp, ``MatrixInputs.inputs_hyp,
  ``MatrixInputs.value_sum, ``MatrixInputs.value_integrable, ``MatrixInputs.raw_eval,
  ``MatrixInputs.value_integral, ``MatrixInputs.candidate_mean, ``MatrixInputs.residual_zero,
  ``MatrixInputs.residual_eq, ``MatrixInputs.candidate_residual, ``MatrixInputs.prefix_hyp,
  ``MatrixInputs.candidate_centered, ``MatrixInputs.candidate_comparison,
  ``MatrixInputs.mixed_prefix, ``MatrixInputs.residual_comparison,
  ``MatrixInputs.measurable_population, ``MatrixInputs.measurable_sampleView,
  ``MatrixInputs.observation_law, ``MatrixInputs.measurable_observe,
  ``MatrixInputs.group_disintegrate, ``MatrixInputs.transfer, ``MatrixInputs.observed_matrix,
  ``MatrixInputs.observed_value, ``MatrixInputs.conditional_mean]

-- GraphClustering.MatrixSearch
private meta def auditBlock61 : Array Name := #[
  ``MatrixSearch.info_admissible, ``MatrixSearch.groupView_probability,
  ``MatrixSearch.groupView_first, ``MatrixSearch.applyLists_error, ``MatrixSearch.procedure_risk,
  ``MatrixSearch.procedure_curve, ``MatrixSearch.proposition6_upper, ``MatrixSearch.risk_lower,
  ``MatrixSearch.Uniform.success, ``MatrixSearch.uniform_squares, ``MatrixSearch.proposition6_iff,
  ``MatrixSearch.proposition6, ``MatrixSearch.Lists.mono, ``MatrixSearch.nets_unknown,
  ``MatrixSearch.deterministic_lists, ``MatrixSearch.measurable_estimate, ``MatrixSearch.detects,
  ``MatrixSearch.error_eq, ``MatrixSearch.distance_le, ``MatrixSearch.clock_exact,
  ``MatrixSearch.eventually_size, ``MatrixSearch.verified, ``MatrixSearch.measurable_error,
  ``MatrixSearch.listRisk_antitone, ``MatrixSearch.error_le_listRisk, ``MatrixSearch.minimum_pos,
  ``MatrixSearch.listRisk_eventually, ``MatrixSearch.lemma7_ii, ``MatrixSearch.list_consistency]

-- GraphClustering.MatrixSearch.General
private meta def auditBlock62 : Array Name := #[
  ``MatrixSearch.General.select_measurable, ``MatrixSearch.General.select_dominates,
  ``MatrixSearch.General.select_chosen, ``MatrixSearch.General.select_nonneg,
  ``MatrixSearch.General.mem_grid, ``MatrixSearch.General.measurable_answer,
  ``MatrixSearch.General.winner, ``MatrixSearch.General.bad_subset_early,
  ``MatrixSearch.General.Verified.comparison, ``MatrixSearch.General.Verified.count_shells,
  ``MatrixSearch.General.Verified.all, ``MatrixSearch.General.Verified.best,
  ``MatrixSearch.General.Verified.early, ``MatrixSearch.General.search_bound,
  ``MatrixSearch.General.measurable_first, ``MatrixSearch.General.iid_drop,
  ``MatrixSearch.General.iid_first, ``MatrixSearch.General.measurable_firstView,
  ``MatrixSearch.General.measurable_read, ``MatrixSearch.General.observe_first,
  ``MatrixSearch.General.deterministic_chance, ``MatrixSearch.General.deterministic_error,
  ``MatrixSearch.General.arcRisk_zero, ``MatrixSearch.General.limsup_arc,
  ``MatrixSearch.General.uniform_consistency, ``MatrixSearch.General.cost_plus_arc,
  ``MatrixSearch.General.shell_le, ``MatrixSearch.General.shell_width,
  ``MatrixSearch.General.shell_separated, ``MatrixSearch.General.shell_exp,
  ``MatrixSearch.General.shell_cost, ``MatrixSearch.General.shell_radius,
  ``MatrixSearch.General.early_of_far, ``MatrixSearch.General.shell_early,
  ``MatrixSearch.General.shell_of_distance, ``MatrixSearch.General.shell_count,
  ``MatrixSearch.General.cover_choice]

-- GraphClustering.CandidateNet
private meta def auditBlock63 : Array Name := #[
  ``CandidateNet.Raw.dist_zero, ``CandidateNet.Raw.adjust_valid, ``CandidateNet.adjust_dist,
  ``CandidateNet.Feasible.valid, ``CandidateNet.Close.adjust, ``CandidateNet.mem_axes,
  ``CandidateNet.axes_card, ``CandidateNet.axes_nonempty, ``CandidateNet.linear_axes,
  ``CandidateNet.sq_diff, ``CandidateNet.ball_diameter, ``CandidateNet.Range.square_sum,
  ``CandidateNet.Range.profile_count, ``CandidateNet.weighted_bounds, ``CandidateNet.Range.mean,
  ``CandidateNet.Range.r_norm, ``CandidateNet.Range.factor_bounds, ``CandidateNet.Range.cost_eq,
  ``CandidateNet.gram_range, ``CandidateNet.Range.edge_bounds, ``CandidateNet.key_exists,
  ``CandidateNet.key_spec, ``CandidateNet.unknown_eq, ``CandidateNet.fields_card,
  ``CandidateNet.read_le, ``CandidateNet.diameter_one, ``CandidateNet.keep,
  ``CandidateNet.Range.field_control, ``CandidateNet.Range.cell_diameter,
  ``CandidateNet.compact_box, ``CandidateNet.lower_positive, ``CandidateNet.cont_sum,
  ``CandidateNet.lower_continuous, ``CandidateNet.lower_smul, ``CandidateNet.lower_uniform,
  ``CandidateNet.lower_gram, ``CandidateNet.coercive, ``CandidateNet.cone_sum,
  ``CandidateNet.dominant, ``CandidateNet.Layer.symm, ``CandidateNet.Range.corrected,
  ``CandidateNet.Range.thickness, ``CandidateNet.orient, ``CandidateNet.Range.cone,
  ``CandidateNet.bucket_lt, ``CandidateNet.same_bucket, ``CandidateNet.bins_le,
  ``CandidateNet.bucket_code, ``CandidateNet.Selected.subset, ``CandidateNet.Range.count_bins,
  ``CandidateNet.Range.count_near, ``CandidateNet.Valid.dist_zero, ``CandidateNet.Range.total,
  ``CandidateNet.spread_nonneg, ``CandidateNet.missing_coord, ``CandidateNet.Range.block_near,
  ``CandidateNet.triple_dist, ``CandidateNet.accurate, ``CandidateNet.Accept.near_strength,
  ``CandidateNet.Accept.layer, ``CandidateNet.Range.selected, ``CandidateNet.gram_columns,
  ``CandidateNet.linear_sum, ``CandidateNet.pivot_pos, ``CandidateNet.Range.pivot,
  ``CandidateNet.thin_spec, ``CandidateNet.grid_size, ``CandidateNet.mem_entries,
  ``CandidateNet.degree_runs, ``CandidateNet.freq_runs, ``CandidateNet.Range.energy_lip,
  ``CandidateNet.square_gap, ``CandidateNet.Range.factor_gap, ``CandidateNet.sensitivity_pos,
  ``CandidateNet.Range.interaction_gap, ``CandidateNet.norm_gap, ``CandidateNet.raw_square,
  ``CandidateNet.lipschitz_cost, ``CandidateNet.Setup.packed, ``CandidateNet.Setup.quality,
  ``CandidateNet.freq_le, ``CandidateNet.preprocess, ``CandidateNet.fit_box,
  ``CandidateNet.Setup.failure_measurable, ``CandidateNet.Setup.list_law,
  ``CandidateNet.Setup.program, ``CandidateNet.height_nonneg, ``CandidateNet.phi_bound,
  ``CandidateNet.near_level, ``CandidateNet.margin_nonneg, ``CandidateNet.Close.accept,
  ``CandidateNet.Close.cover, ``CandidateNet.stable, ``CandidateNet.geometry,
  ``CandidateNet.Valid.bounded, ``CandidateNet.target_error, ``CandidateNet.round_up,
  ``CandidateNet.round_down, ``CandidateNet.round_graph, ``CandidateNet.loading,
  ``CandidateNet.root_half, ``CandidateNet.rounded, ``CandidateNet.noise_range,
  ``CandidateNet.noise_zero, ``CandidateNet.Window.slack, ``CandidateNet.Window.ready,
  ``CandidateNet.Ready.close, ``CandidateNet.limits, ``CandidateNet.original, ``CandidateNet.setup,
  ``CandidateNet.Setup.range, ``CandidateNet.Setup.diameter, ``CandidateNet.Setup.thickness,
  ``CandidateNet.Setup.ready, ``CandidateNet.curvature_pos, ``CandidateNet.expansion,
  ``CandidateNet.quadratic_step, ``CandidateNet.Range.expand_edge, ``CandidateNet.block_sq,
  ``CandidateNet.Range.tangent, ``CandidateNet.Setup.input_count, ``CandidateNet.Setup.packed_all,
  ``CandidateNet.Setup.total_all]

-- GraphClustering.NetEval
private meta def auditBlock64 : Array Name := #[
  ``NetEval.Expr.safe_bind, ``NetEval.Checked.comp, ``NetEval.approxMass_error,
  ``NetEval.approxFirst_error, ``NetEval.energyReady_of_box, ``NetEval.energy_certificate,
  ``NetEval.approx_certificate, ``NetEval.posterior_certificate, ``NetEval.vertex_checked,
  ``NetEval.endpoint_checked, ``NetEval.energy_checked, ``NetEval.posterior_checked,
  ``NetEval.energy_poly, ``NetEval.approx_checked, ``NetEval.approx_computes, ``NetEval.denom_pos,
  ``NetEval.energy_error, ``NetEval.approx_error, ``NetEval.err_nonneg, ``NetEval.expApprox_bounds,
  ``NetEval.approxPhi_bounds, ``NetEval.approxMass_bounds, ``NetEval.approxSizeMass_bounds,
  ``NetEval.square_error, ``NetEval.vertex_bounds, ``NetEval.endpoint_bounds,
  ``NetEval.Within.ratio, ``NetEval.Close.abs_sub, ``NetEval.approxPosterior_bounds,
  ``NetEval.approxPosterior_sum, ``NetEval.approxPosterior_error,
  ``NetEval.approxPosterior_eventually, ``NetEval.approxAvg_bounds, ``NetEval.approxAvg_error,
  ``NetEval.work_bounds, ``NetEval.rowWork_mono, ``NetEval.avgWork_mono,
  ``NetEval.expApprox_checked, ``NetEval.approxPhi_checked, ``NetEval.mean_checked,
  ``NetEval.approxMass_checked, ``NetEval.Ready.mean_pos, ``NetEval.Ready.mass_pos,
  ``NetEval.cg_checked, ``NetEval.approxSizeMass_checked, ``NetEval.approxPosterior_checked,
  ``NetEval.approxAvg_checked]

-- GraphClustering.NetEval.Checked
private meta def auditBlock65 : Array Name := #[
  ``NetEval.Checked.computes, ``NetEval.Checked.restrict, ``NetEval.Checked.var,
  ``NetEval.Checked.zero, ``NetEval.Checked.one, ``NetEval.Checked.mono, ``NetEval.Checked.congr,
  ``NetEval.Checked.add, ``NetEval.Checked.sub, ``NetEval.Checked.mul, ``NetEval.Checked.div,
  ``NetEval.Checked.nat, ``NetEval.Checked.factorial, ``NetEval.Checked.pow, ``NetEval.Checked.sum,
  ``NetEval.Checked.sum_fin, ``NetEval.Checked.sum_range]

-- GraphClustering.NetEval.Within
private meta def auditBlock66 : Array Name := #[
  ``NetEval.Within.scale, ``NetEval.Within.mul, ``NetEval.Within.div, ``NetEval.Within.sum,
  ``NetEval.Within.abs_sub]

-- GraphClustering.NetEval.Expr
private meta def auditBlock67 : Array Name := #[
  ``NetEval.Expr.eval_bind, ``NetEval.Expr.field_bind, ``NetEval.Expr.ops_bind]

-- GraphClustering.NetEval.Computes
private meta def auditBlock68 : Array Name := #[
  ``NetEval.Computes.var, ``NetEval.Computes.zero, ``NetEval.Computes.one, ``NetEval.Computes.mono,
  ``NetEval.Computes.congr, ``NetEval.Computes.relax, ``NetEval.Computes.add,
  ``NetEval.Computes.sub, ``NetEval.Computes.mul, ``NetEval.Computes.div, ``NetEval.Computes.sqrt,
  ``NetEval.Computes.branch, ``NetEval.Computes.comp, ``NetEval.Computes.nat,
  ``NetEval.Computes.factorial, ``NetEval.Computes.pow, ``NetEval.Computes.sum,
  ``NetEval.Computes.sum_fin, ``NetEval.Computes.sum_range]

-- GraphClustering.NetFit
private meta def auditBlock69 : Array Name := #[
  ``NetFit.fit_grid, ``NetFit.fit_estimation, ``NetFit.loss_dist, ``NetFit.fit_accuracy,
  ``NetFit.fit_tail, ``NetFit.basic_of_field, ``NetFit.key_test, ``NetFit.flag_runs,
  ``NetFit.select_runs, ``NetFit.fit_runs, ``NetFit.fit_measurable, ``NetFit.scale_pos,
  ``NetFit.scale_spec, ``NetFit.enlarge, ``NetFit.code_card, ``NetFit.point_total, ``NetFit.cover,
  ``NetFit.fit_joint, ``NetFit.point_checked, ``NetFit.entry_checked, ``NetFit.score_checked,
  ``NetFit.eligible_test, ``NetFit.fitWork_poly, ``NetFit.select_certificate,
  ``NetFit.fit_certificate, ``NetFit.winner_unique, ``NetFit.select_eq, ``NetFit.select_spec,
  ``NetFit.fit_spec, ``NetFit.transfer, ``NetFit.joint_of_fit]

-- GraphClustering.NetFit.Runs
private meta def auditBlock70 : Array Name := #[
  ``NetFit.Runs.checked, ``NetFit.Runs.computes, ``NetFit.Runs.mono, ``NetFit.Runs.congr,
  ``NetFit.Runs.mul, ``NetFit.Runs.sub, ``NetFit.Runs.add, ``NetFit.Runs.sum, ``NetFit.Runs.prod,
  ``NetFit.Runs.measurable]

-- GraphClustering.NetFit.Test
private meta def auditBlock71 : Array Name := #[
  ``NetFit.Test.mono, ``NetFit.Test.congr, ``NetFit.Test.le, ``NetFit.Test.not, ``NetFit.Test.and,
  ``NetFit.Test.imp, ``NetFit.Test.all, ``NetFit.Test.all_fin]

-- GraphClustering.CandidateNet.Work
private meta def auditBlock72 : Array Name := #[
  ``CandidateNet.Work.mesh_length, ``CandidateNet.Work.compile_mesh,
  ``CandidateNet.Work.candidates_polynomial, ``CandidateNet.Work.Cap.const,
  ``CandidateNet.Work.Cap.relax, ``CandidateNet.Work.Cap.add, ``CandidateNet.Work.Cap.mul,
  ``CandidateNet.Work.Cap.scaled, ``CandidateNet.Work.Cap.times, ``CandidateNet.Work.mesh_cap,
  ``CandidateNet.Work.approx_cap, ``CandidateNet.Work.row_cap, ``CandidateNet.Work.work_polynomial,
  ``CandidateNet.Work.Sized.polynomial, ``CandidateNet.Work.coordinate_test,
  ``CandidateNet.Work.valid_iff, ``CandidateNet.Work.valid_test, ``CandidateNet.Work.accept_iff,
  ``CandidateNet.Work.guard_test, ``CandidateNet.Work.certified, ``CandidateNet.Work.approximation,
  ``CandidateNet.Work.strength_test, ``CandidateNet.Work.literal, ``CandidateNet.Work.weight,
  ``CandidateNet.Work.rate, ``CandidateNet.Work.eval_mean, ``CandidateNet.Work.eval_cg,
  ``CandidateNet.Work.raw_q, ``CandidateNet.Work.raw_r, ``CandidateNet.Work.raw_t,
  ``CandidateNet.Work.raw_mass, ``CandidateNet.Work.gate_mass, ``CandidateNet.Work.pass.pos,
  ``CandidateNet.Work.point_q, ``CandidateNet.Work.point_r, ``CandidateNet.Work.point_t,
  ``CandidateNet.Work.point_mass, ``CandidateNet.Work.point_root, ``CandidateNet.Work.point_cov,
  ``CandidateNet.Work.point_input, ``CandidateNet.Work.eval_slack, ``CandidateNet.Work.eval_radius,
  ``CandidateNet.Work.filter_bound, ``CandidateNet.Work.Sized.cost,
  ``CandidateNet.Work.machine_exists, ``CandidateNet.Work.Domain.radius,
  ``CandidateNet.Work.Implements.kept_eq, ``CandidateNet.Work.Implements.safe,
  ``CandidateNet.Work.Implements.outputs, ``CandidateNet.Work.Implements.mem_iff,
  ``CandidateNet.Work.Row.Correct.before_strength, ``CandidateNet.Work.row_bound,
  ``CandidateNet.Work.row_exists, ``CandidateNet.Work.charge_le, ``CandidateNet.Work.Scalar.read,
  ``CandidateNet.Work.Scalar.one, ``CandidateNet.Work.Scalar.zero, ``CandidateNet.Work.Scalar.mono,
  ``CandidateNet.Work.Scalar.congr, ``CandidateNet.Work.Scalar.restrict,
  ``CandidateNet.Work.Scalar.add, ``CandidateNet.Work.Scalar.sub, ``CandidateNet.Work.Scalar.mul,
  ``CandidateNet.Work.Scalar.div, ``CandidateNet.Work.Scalar.sq, ``CandidateNet.Work.Scalar.sqrt,
  ``CandidateNet.Work.Scalar.abs, ``CandidateNet.Work.Scalar.sum,
  ``CandidateNet.Work.Scalar.sum_fin, ``CandidateNet.Work.Scalar.substitute,
  ``CandidateNet.Work.Scalar.le, ``CandidateNet.Work.Tests.mono, ``CandidateNet.Work.Tests.congr,
  ``CandidateNet.Work.Tests.always, ``CandidateNet.Work.Tests.and, ``CandidateNet.Work.Tests.not,
  ``CandidateNet.Work.Tests.conditional, ``CandidateNet.Work.Scalar.lt,
  ``CandidateNet.Work.Scalar.eq, ``CandidateNet.Work.Tests.all, ``CandidateNet.Work.Tests.all_fin,
  ``CandidateNet.Work.Tests.unpack, ``CandidateNet.Work.Domain.halve,
  ``CandidateNet.Work.Machine.sweep_length, ``CandidateNet.Work.Machine.sweep_at,
  ``CandidateNet.Work.Implements.sweep_safe, ``CandidateNet.Work.Sized.sweep_bound,
  ``CandidateNet.Work.levels_le, ``CandidateNet.Work.Sized.sweep_polynomial,
  ``CandidateNet.Work.all_scales, ``CandidateNet.Work.sep_exists, ``CandidateNet.Work.scan_true,
  ``CandidateNet.Work.select_length, ``CandidateNet.Work.select_mem,
  ``CandidateNet.Work.select_nodup, ``CandidateNet.Work.select_eq, ``CandidateNet.Work.scan_bound,
  ``CandidateNet.Work.select_bound]

-- GraphClustering.PairCount
private meta def auditBlock73 : Array Name := #[
  ``PairCount.tilting, ``PairCount.tilt_mass, ``PairCount.emp_mass_pos, ``PairCount.change_mass,
  ``PairCount.permutation_bound, ``PairCount.avg_emp, ``PairCount.normalizer_power,
  ``PairCount.pairing_estimate, ``PairCount.halfCost_pos, ``PairCount.gaussian_side,
  ``PairCount.gaussian_sum, ``PairCount.gaussian_mesh_sum, ``PairCount.mesh_bound,
  ``PairCount.hist_sum, ``PairCount.hist_eq, ``PairCount.hist_prod, ``PairCount.hist_add,
  ``PairCount.hist_comp, ``PairCount.fromBins_val, ``PairCount.fromBins_comp, ``PairCount.ways_pos,
  ``PairCount.grouping_card, ``PairCount.shuffle, ``PairCount.atom_nonneg, ``PairCount.mass_eq,
  ``PairCount.mass_le, ``PairCount.node_nonneg, ``PairCount.node_le, ``PairCount.node_exists,
  ``PairCount.le_meshSum, ``PairCount.cost_pos, ``PairCount.pairing_mesh, ``PairCount.emp_nonneg,
  ``PairCount.emp_sum, ``PairCount.term_nonneg, ``PairCount.term_succ, ``PairCount.term_peak,
  ``PairCount.emp_atom, ``PairCount.emp_mode, ``PairCount.bump_sum, ``PairCount.atom_succ,
  ``PairCount.cubic_pos, ``PairCount.improve, ``PairCount.shorter, ``PairCount.short_bound,
  ``PairCount.center_exists, ``PairCount.avg_spin, ``PairCount.penalty_range,
  ``PairCount.constant_moments, ``PairCount.small_moment, ``PairCount.spin_left,
  ``PairCount.spin_right, ``PairCount.normalizer_le, ``PairCount.bit_sq, ``PairCount.abs_bit,
  ``PairCount.spin_sq, ``PairCount.abs_spin, ``PairCount.edge_range, ``PairCount.factor_range,
  ``PairCount.share_pos, ``PairCount.tilt_pair, ``PairCount.normalize_formula,
  ``PairCount.factor_moment, ``PairCount.mix_cubic, ``PairCount.step_hit, ``PairCount.push_le,
  ``PairCount.mixed_hit, ``PairCount.pair_bound, ``PairCount.log_tangent, ``PairCount.log_quadratic,
  ``PairCount.factor_difference, ``PairCount.penalty_difference, ``PairCount.center_moment,
  ``PairCount.center_sum, ``PairCount.value_difference, ``PairCount.push_sum,
  ``PairCount.push_commute, ``PairCount.sum_bump, ``PairCount.step_sum, ``PairCount.unzip_hist,
  ``PairCount.link_sum, ``PairCount.iid_step, ``PairCount.iid_mass, ``PairCount.step_atom_le]

-- GraphClustering.PairTest
private meta def auditBlock74 : Array Name := #[
  ``PairTest.direction_concentration, ``PairTest.measurable_score,
  ``PairTest.directionEvent_measurable, ``PairTest.direction_inner, ``PairTest.signal_error,
  ``PairTest.measurable_observeNetwork, ``PairTest.experiment_failure,
  ``PairTest.experiment_pairings, ``PairTest.growing_hyp, ``PairTest.growing_remainder,
  ``PairTest.growing_rule, ``PairTest.growing_variance, ``PairTest.growing_path,
  ``PairTest.growing_bounds, ``PairTest.direction_limit, ``PairTest.consistent_network,
  ``PairTest.mixed_path_bounds, ``PairTest.remainder_of_diagrams, ``PairTest.consistent,
  ``PairTest.Rule.measurable_accept, ``PairTest.Law.prob_observed, ``PairTest.Law.prob_bound,
  ``PairTest.Law.error_bound, ``PairTest.error_tendsto_zero, ``PairTest.cycleScore_memLp,
  ``PairTest.cycleScore_mean, ``PairTest.Law.CycleConditions.moments, ``PairTest.consistent_cycles,
  ``PairTest.cycleScore_eq_weightedScore, ``PairTest.variance_cycleScore,
  ``PairTest.Law.PairingConditions.cycles, ``PairTest.consistent_of_pairings,
  ``PairTest.vertexLaw_apply, ``PairTest.vertexLaw_support, ``PairTest.vertexLaw_valid,
  ``PairTest.vertexLaw_prob, ``PairTest.vertexLaw_real, ``PairTest.vertexLaw_discrete,
  ``PairTest.vertexLaw_graph]

-- GraphClustering.Replicate
private meta def auditBlock75 : Array Name := #[
  ``Replicate.paired_survival, ``Replicate.paired_survival_clock, ``Replicate.proposition29_graph,
  ``Replicate.group_error, ``Replicate.critical_one, ``Replicate.group_keep,
  ``Replicate.group_conclude, ``Replicate.proposition29_three, ``Replicate.reorder,
  ``Replicate.mpacked, ``Replicate.angle_at, ``Replicate.angle_image, ``Replicate.pass_meas,
  ``Replicate.good_restrict, ``Replicate.bounded_restrict, ``Replicate.both_one,
  ``Replicate.both_le, ``Replicate.both_score, ``Replicate.both_clear, ``Replicate.Damping.middle,
  ``Replicate.medium_bound, ``Replicate.mcube, ``Replicate.peak_bound, ``Replicate.inside_ae,
  ``Replicate.axis_volume, ``Replicate.cube_volume, ``Replicate.damped_integral,
  ``Replicate.estimates, ``Replicate.per_law, ``Replicate.keep, ``Replicate.conclude,
  ``Replicate.direction_half, ``Replicate.reserve_eq, ``Replicate.lead_bound,
  ``Replicate.rest_bound, ``Replicate.fine_integral, ``Replicate.same_context,
  ``Replicate.context_int, ``Replicate.context_base, ``Replicate.mgraphEvent,
  ``Replicate.mgraphWeight, ``Replicate.mgraphSignal, ``Replicate.mencode,
  ``Replicate.graph_calibration, ``Replicate.initial25, ``Replicate.graphX_eq,
  ``Replicate.graphX_norm, ``Replicate.graph_mixed, ``Replicate.graph_kept, ``Replicate.graph_dir,
  ``Replicate.graph_draw, ``Replicate.graph_forms, ``Replicate.graph_limits,
  ``Replicate.graphSet_meas, ``Replicate.graph_error, ``Replicate.graph_keep,
  ``Replicate.graph_conclude, ``Replicate.graph_pair_fixed, ``Replicate.graph_packed,
  ``Replicate.group_weight, ``Replicate.group_kept, ``Replicate.group_lower, ``Replicate.group_dot,
  ``Replicate.group_dot_bound, ``Replicate.group_forms, ``Replicate.quarter_diff,
  ``Replicate.last_search, ``Replicate.last_scale, ``Replicate.last_ge, ``Replicate.score_size,
  ``Replicate.small_at_last, ``Replicate.positive_excess, ``Replicate.excess_budget,
  ``Replicate.drift_all, ``Replicate.score_range_event, ``Replicate.mpair, ``Replicate.mprod,
  ``Replicate.image_int, ``Replicate.three_prod, ``Replicate.image_iid, ``Replicate.tensor,
  ``Replicate.Initial.mass_iid, ``Replicate.Initial.image, ``Replicate.Initial.calibrate_iid,
  ``Replicate.mlatentTest, ``Replicate.Initial.observation, ``Replicate.menvelope,
  ``Replicate.env_upper, ``Replicate.exponent_le, ``Replicate.gaussian_int,
  ``Replicate.gaussConst_pos, ``Replicate.axis_bound, ``Replicate.negative, ``Replicate.mpairWeight,
  ``Replicate.mangle, ``Replicate.integrated, ``Replicate.bound_fixed,
  ``Replicate.supported_density, ``Replicate.finite_envelope, ``Replicate.sigma_density,
  ``Replicate.iid_density, ``Replicate.joint, ``Replicate.entries_operator,
  ``Replicate.operator_entries, ``Replicate.symm_entries, ``Replicate.symm_operator,
  ``Replicate.trace_operator, ``Replicate.trace_entries, ``Replicate.trace_entries_pow,
  ``Replicate.trace_operator_pow, ``Replicate.operator_apply, ``Replicate.entries_apply,
  ``Replicate.operator_pow_apply, ``Replicate.norm_dot, ``Replicate.inner_dot,
  ``Replicate.norm_operator, ``Replicate.form_operator, ``Replicate.continuous_entries,
  ``Replicate.continuous_operator, ``Replicate.peak_attained, ``Replicate.le_peak,
  ``Replicate.peak_le, ``Replicate.mpeak, ``Replicate.mtestBound, ``Replicate.max_angle,
  ``Replicate.test_barrier, ``Replicate.mmeans, ``Replicate.mweight, ``Replicate.mterm,
  ``Replicate.mL, ``Replicate.mcut, ``Replicate.observation, ``Replicate.product_swap,
  ``Replicate.is_product, ``Replicate.mdensity, ``Replicate.marginal, ``Replicate.product_int,
  ``Replicate.sqrt_sub, ``Replicate.rate_error, ``Replicate.rate_upper, ``Replicate.spacing_pos,
  ``Replicate.spacing_sq, ``Replicate.tight_rate, ``Replicate.Forms.means_eq,
  ``Replicate.score_barrier, ``Replicate.prod_ex, ``Replicate.growth_nonneg, ``Replicate.quad_le,
  ``Replicate.product_ceiling, ``Replicate.ceiling_le, ``Replicate.maxCos_le,
  ``Replicate.product_growth, ``Replicate.fourth_drop, ``Replicate.high_growth, ``Replicate.pi_int,
  ``Replicate.rect_indicator, ``Replicate.ind_mul, ``Replicate.pi_density, ``Replicate.shift_set,
  ``Replicate.pi_shift, ``Replicate.pi_kernel, ``Replicate.profile_norm, ``Replicate.profile_lower,
  ``Replicate.graph_amp, ``Replicate.graph_eligible, ``Replicate.profile_eval,
  ``Replicate.profile_unit, ``Replicate.profile_gap, ``Replicate.profile_dot,
  ``Replicate.graph_target, ``Replicate.WeightOK.fourth, ``Replicate.WeightOK.second,
  ``Replicate.Regular.inputs, ``Replicate.Regular.alpha, ``Replicate.Regular.hyp,
  ``Replicate.aspect, ``Replicate.score_ready, ``Replicate.scale_pos, ``Replicate.rho_eq,
  ``Replicate.cube_root, ``Replicate.rho_cube, ``Replicate.scale_cube, ``Replicate.test_cube,
  ``Replicate.log_inf, ``Replicate.log_scale, ``Replicate.scale_zero, ``Replicate.rho_zero,
  ``Replicate.test_zero, ``Replicate.sqrt_test_zero, ``Replicate.floor_pos, ``Replicate.floor_zero,
  ``Replicate.clock_inf, ``Replicate.clock_id, ``Replicate.clock_bound, ``Replicate.clock_fine,
  ``Replicate.scale_le_rho, ``Replicate.rho_le, ``Replicate.scale_floor, ``Replicate.scale_upper,
  ``Replicate.test_lower, ``Replicate.test_size, ``Replicate.excess_range,
  ``Replicate.supercritical, ``Replicate.bundle_law, ``Replicate.mscore, ``Replicate.score_zero,
  ``Replicate.truncate_order, ``Replicate.short_score, ``Replicate.short_mean,
  ``Replicate.centered_score, ``Replicate.time_eq, ``Replicate.score_variance,
  ``Replicate.score_center, ``Replicate.normalize, ``Replicate.dir_pair, ``Replicate.spike_feature,
  ``Replicate.matrix_smul, ``Replicate.matrix_add, ``Replicate.data_matrix, ``Replicate.coord_level,
  ``Replicate.coord_offset, ``Replicate.spike_rate, ``Replicate.noise_add,
  ``Replicate.radial_bounds, ``Replicate.radial_regular, ``Replicate.radial_rate,
  ``Replicate.amp_lower, ``Replicate.amp_upper, ``Replicate.Side.mono, ``Replicate.tailConst_pos,
  ``Replicate.time_nonneg, ``Replicate.tail_sum, ``Replicate.raw_tail, ``Replicate.barrier_tail,
  ``Replicate.shellConst_pos, ``Replicate.apart_bound, ``Replicate.spacing_one,
  ``Replicate.spacing_le, ``Replicate.pow_exp, ``Replicate.dyadic_growth, ``Replicate.cost_real,
  ``Replicate.shell_bound, ``Replicate.core_pos, ``Replicate.fine_pos, ``Replicate.exp_core,
  ``Replicate.fine_negative, ``Replicate.aligned, ``Replicate.start_law, ``Replicate.null_at,
  ``Replicate.miss_at, ``Replicate.top_pos, ``Replicate.scale_lower, ``Replicate.scale_lt,
  ``Replicate.choose_scale, ``Replicate.clear_meas, ``Replicate.total_antitone]

-- GraphClustering.Replicate
private meta def auditBlock76 : Array Name := #[
  ``Replicate.clear_fail, ``Replicate.clear_miss, ``Replicate.initial28, ``Replicate.group_packed,
  ``Replicate.surcharge_nonneg, ``Replicate.short, ``Replicate.width_fine,
  ``Replicate.reserve_small, ``Replicate.high_event, ``Replicate.medium, ``Replicate.growth_limit,
  ``Replicate.alignment, ``Replicate.large_A, ``Replicate.LargeA.reserve, ``Replicate.null_rate,
  ``Replicate.test_failure, ``Replicate.direction_small, ``Replicate.error_small,
  ``Replicate.outer_event, ``Replicate.clock_sq, ``Replicate.below_phase,
  ``Replicate.probeTolerance_pos, ``Replicate.regimes_event, ``Replicate.ready_event,
  ``Replicate.rate_positive, ``Replicate.rate_small, ``Replicate.rate_aspect,
  ``Replicate.fineConst_bounds, ``Replicate.spacing_anti, ``Replicate.Regimes.negative_shell,
  ``Replicate.Regimes.positive_case]

-- GraphClustering.Replicate.Paired
private meta def auditBlock77 : Array Name := #[
  ``Replicate.Paired.passes_meas, ``Replicate.Paired.sum_centered, ``Replicate.Paired.discrepancy,
  ``Replicate.Paired.cover, ``Replicate.Paired.restrict_le, ``Replicate.Paired.low_meas,
  ``Replicate.Paired.gaussian_bound, ``Replicate.Paired.conditional_le,
  ``Replicate.Paired.form_rates, ``Replicate.Paired.Ready.barrier, ``Replicate.Paired.couple_event,
  ``Replicate.Paired.horizon_event, ``Replicate.Paired.ready, ``Replicate.Paired.mean_mono,
  ``Replicate.Paired.mean_lower, ``Replicate.Paired.drift_event, ``Replicate.Paired.trace_gap,
  ``Replicate.Paired.tail, ``Replicate.Paired.mixed_prefix, ``Replicate.Paired.same_cov,
  ``Replicate.Paired.cross_cov]

-- GraphClustering.Path.Basis
private meta def auditBlock78 : Array Name := #[
  ``Path.Basis.profile_sq_bound, ``Path.Basis.profiles_bounded, ``Path.Basis.scalar_bound,
  ``Path.Basis.raw_eq_truncate, ``Path.Basis.raw_expansion, ``Path.Basis.avoiding_weights,
  ``Path.Basis.factor_partition, ``Path.Basis.partElement_measurable,
  ``Path.Basis.element_partition, ``Path.Basis.element_difference, ``Path.Basis.chain_const,
  ``Path.Basis.chain_pair, ``Path.Basis.coeff_bound, ``Path.Basis.chain_expansion,
  ``Path.Basis.linear_expansion, ``Path.Basis.open_expansion, ``Path.Basis.trace_expansion,
  ``Path.Basis.mixed_expansion, ``Path.Basis.word_card, ``Path.Basis.word_card_bound,
  ``Path.Basis.rawEvent_of_five, ``Path.Basis.uniform_raw, ``Path.Basis.cutoff_growth,
  ``Path.Basis.bounded_of_subcritical, ``Path.Basis.uniform_forms, ``Path.Basis.statistic_open,
  ``Path.Basis.statistic_trace, ``Path.Basis.statistic_mixed, ``Path.Basis.uniform_five,
  ``Path.Basis.conditional_prob, ``Path.Basis.element_measurable, ``Path.Basis.statistic_expansion,
  ``Path.Basis.untruncated, ``Path.Basis.excluded_real, ``Path.Basis.atomLaw_apply,
  ``Path.Basis.atomLaw_prob, ``Path.Basis.atomLaw_single, ``Path.Basis.posteriorLaw_prob,
  ``Path.Basis.drawLaw_prob, ``Path.Basis.loadingAt_measurable, ``Path.Basis.fiber_measurable,
  ``Path.Basis.fiber_iff, ``Path.Basis.drawLaw_row, ``Path.Basis.rowWeight_nonneg,
  ``Path.Basis.prod_rowWeight, ``Path.Basis.loadingAt_map, ``Path.Basis.piece_measurable,
  ``Path.Basis.piece_mem, ``Path.Basis.sampler_preimage, ``Path.Basis.sampler_measurable,
  ``Path.Basis.piece_measure, ``Path.Basis.sampler_preserving, ``Path.Basis.drawGraph_upper,
  ``Path.Basis.dropBlock_measurable, ``Path.Basis.dropBlock_away, ``Path.Basis.drawGraph_dropBlock,
  ``Path.Basis.drawType_dropBlock, ``Path.Basis.sampler_dropBlock_unchanged,
  ``Path.Basis.erasedElement_measurable, ``Path.Basis.lossPower_measurable,
  ``Path.Basis.LossBounds.deletion, ``Path.Basis.uniform_raw_sampler,
  ``Path.Basis.partFactor_dropBlock, ``Path.Basis.fitted_paths_of_blocks,
  ``Path.Basis.walkSuccess_measurable, ``Path.Basis.walkSuccess_of_family,
  ``Path.Basis.fitted_walk_bounds, ``Path.Basis.MeanBounds.enlarge, ``Path.Basis.walk_grid_blocks,
  ``Path.Basis.cutoff_exists, ``Path.Basis.walkCutoff_spec, ``Path.Basis.walkFamily_eq,
  ``Path.Basis.walkFamily_bounds, ``Path.Basis.generating_calibration, ``Path.Basis.FitGrid.mem,
  ``Path.Basis.walkMass_nonneg, ``Path.Basis.walkLaw_prob, ``Path.Basis.walkLaw_real,
  ``Path.Basis.walk_grid_transfer, ``Path.Basis.walkJointSuccess_measurable,
  ``Path.Basis.walkLaw_graph, ``Path.Basis.fitted_walk_joint, ``Path.Basis.generating_transport,
  ``Path.Basis.walk_true, ``Path.Basis.true_walk_bounds]

-- GraphClustering.Path.Color
private meta def auditBlock79 : Array Name := #[
  ``Path.Color.avg_equiv, ``Path.Color.avg_const, ``Path.Color.avg_sum, ``Path.Color.avg_prod,
  ``Path.Color.avg_mul, ``Path.Color.avg_mono, ``Path.Color.avg_restrict, ``Path.Color.rho_pos,
  ``Path.Color.rho_inv_le, ``Path.Color.colorful_probability, ``Path.Color.estimate_symm,
  ``Path.Color.estimate_unbiased, ``Path.Color.collect_all, ``Path.Color.estimateCost_mono,
  ``Path.Color.draw_tables, ``Path.Color.fits_mean, ``Path.Color.fits_combine,
  ``Path.Color.fitsAll_approximate, ``Path.Color.hot_word, ``Path.Color.fits_bit_eq,
  ``Path.Color.fits_word, ``Path.Color.hot_word_code, ``Path.Color.reject_sum,
  ``Path.Color.firstColor_hot, ``Path.Color.fits_reject, ``Path.Color.fits_draw,
  ``Path.Color.bits_draw_inputs, ``Path.Color.fitsAll_bit_approximate, ``Path.Color.bitCount_le,
  ``Path.Color.card_bitIndex, ``Path.Color.card_bits, ``Path.Color.estimateCost_onehot,
  ``Path.Color.trialCost_le, ``Path.Color.estimateCost_le, ``Path.Color.approxCost_le,
  ``Path.Color.bitCount_poly, ``Path.Color.total_bit_cost, ``Path.Color.fitsAll_approximate_poly,
  ``Path.Color.fitsAll_bit_poly, ``Path.Color.table_length_power, ``Path.Color.bitError_small,
  ``Path.Color.bitProgram_bounds, ``Path.Color.bitTransfer, ``Path.Color.bit_path_transfer,
  ``Path.Color.polynomial_bit_approximation, ``Path.Color.table_simple_sum, ``Path.Color.state_zero,
  ``Path.Color.state_step, ``Path.Color.card_state, ``Path.Color.ColorInputs.weaken,
  ``Path.Color.fits_state_zero, ``Path.Color.fits_advance, ``Path.Color.fits_state_step,
  ``Path.Color.fitsAll_table, ``Path.Color.fitsAll_estimate, ``Path.Color.width_exists,
  ``Path.Color.width_le, ``Path.Color.width_spec, ``Path.Color.extra_le, ``Path.Color.reject_le,
  ``Path.Color.reject_nonneg, ``Path.Color.miss_nonneg, ``Path.Color.miss_step,
  ``Path.Color.miss_avg, ``Path.Color.draw_ne, ``Path.Color.perm_first, ``Path.Color.perm_draw,
  ``Path.Color.coupled_perm, ``Path.Color.coupled_equal_mass, ``Path.Color.avg_eq_uniform,
  ``Path.Color.coupled_avg, ``Path.Color.avg_at_coord, ``Path.Color.miss_slot,
  ``Path.Color.coupled_pointwise, ``Path.Color.coupled_disagreement, ``Path.Color.bitDraws_test,
  ``Path.Color.bitDraws_tv, ``Path.Color.pathIndex_injective, ``Path.Color.path_envelope_mean,
  ``Path.Color.total_conditional, ``Path.Color.total_mean, ``Path.Color.centered_envelope,
  ``Path.Color.color_law, ``Path.Color.totalWork_bound, ``Path.Color.polynomial_approximation,
  ``Path.Color.table_estimate, ``Path.Color.total_nonneg, ``Path.Color.graph_tail,
  ``Path.Color.fitted_tail, ``Path.Color.budget_nonneg, ``Path.Color.pathError_le,
  ``Path.Color.coefficient_mse, ``Path.Color.budget_mean, ``Path.Color.uniform_path_tail,
  ``Path.Color.avg_add, ``Path.Color.avg_sub, ``Path.Color.avg_div, ``Path.Color.sampleMean_mse,
  ``Path.Color.colorful_abs_sum, ``Path.Color.estimate_sqNorm_le, ``Path.Color.matrixMean_mse,
  ``Path.Color.matrixMean_unbiased, ``Path.Color.matrixMean_symm, ``Path.Color.layer_value,
  ``Path.Color.layer_estimate, ``Path.Color.layer_ops, ``Path.Color.work_bound]

-- GraphClustering.Path
private meta def auditBlock80 : Array Name := #[
  ``Path.degree_exp, ``Path.mass_exp, ``Path.sizeMass_exp, ``Path.cutoff_exp, ``Path.weighted_tail,
  ``Path.mass_tail, ``Path.sizeMass_tail, ``Path.graph_degree_tail, ``Path.Expect_swapped_graph,
  ``Path.degree_truncation, ``Path.degree_indicator_sum, ``Path.weighted_truncation,
  ``Path.degree_truncation_rpow, ``Path.forwardDiff_insert, ``Path.diff_expansion,
  ``Path.forwardDiff_bound, ``Path.deleted_degree, ``Path.deletion_difference, ``Path.swap_transfer,
  ``Path.swap_event, ``Path.edge_count_tail, ``Path.exp_neg_le_pow, ``Path.joint_edge_count_tail,
  ``Path.experiment_probability, ``Path.experiment_real, ``Path.experiment_comparison,
  ``Path.swapFactor_log, ``Path.swapFactor_ratio, ``Path.original_control,
  ``Path.swap_transfer_of_auxiliary, ``Path.integrable_cross_power, ``Path.martingale_even_moment,
  ``Path.independent_deletion_bound, ``Path.independent_deletion_tail, ``Path.mainConstant_nonneg,
  ``Path.mainTerm_approx, ``Path.mainTerm_inner, ``Path.coordinate_product_hasSum,
  ``Path.controlled_summable, ``Path.vector_inner_expansion, ``Path.fromTriple_controlled,
  ``Path.pathTerm_bound, ``Path.embeddingFraction_mem, ``Path.embeddingFraction_error,
  ``Path.mean_le_cg, ``Path.labelPathWeight_nonneg, ``Path.label_weight_control,
  ``Path.labelledTerm_error, ``Path.labelledTerm_approx, ``Path.lengthCost_nonneg,
  ``Path.main_geometric_bound, ``Path.geometric_bound_to_scale, ``Path.labelPathWeight_average,
  ``Path.labelMainTerm_sum, ``Path.embedded_main_term_sum, ``Path.endpointPoisson_bound,
  ``Path.poissonFactor_bound, ``Path.trace_factor_error, ``Path.centered_symm,
  ``Path.product_reverse, ``Path.coefficient_symm, ``Path.coefficient_diag, ``Path.paths_diag,
  ``Path.paths_symm, ``Path.raw_entry, ``Path.raw_diag, ``Path.raw_symm, ``Path.innerTrace_self,
  ``Path.normalized_symm, ``Path.trace_sq, ``Path.Z_nonneg, ``Path.normalized_trace,
  ``Path.normalized_form, ``Path.normalized_innerTrace, ``Path.normalized_trace_pow,
  ``Path.normalized_length, ``Path.length_sq, ``Path.profile_unit, ``Path.raw_to_mixed,
  ``Path.cutoff_rate, ``Path.paths_to_mixed, ``Path.edge_identities, ``Path.endpoint_replacement,
  ``Path.path_sign, ``Path.size_bias_succ, ``Path.endpoint_size_bias, ``Path.edge_second_ratio,
  ``Path.law_sum, ``Path.weight_nonneg, ``Path.law_transfer, ``Path.fit_union,
  ``Path.fitted_failure_uniform, ``Path.fitted_failure, ``Path.graph_support,
  ``Path.fromGraph_loopless, ``Path.fromGraph_degree, ``Path.coordinate_eq, ``Path.lift_inner,
  ``Path.lift_norm, ``Path.summable_admissible, ``Path.profile_lift, ``Path.change_density,
  ``Path.label_second, ``Path.edge_second, ``Path.edge_second_bound, ``Path.density_second,
  ``Path.chi_bounds, ``Path.density_power, ``Path.continuous_vertexSignal, ``Path.rawBounds_closed,
  ``Path.mixedBounds_closed, ``Path.measurable_loading_fibers, ``Path.rawEvent_measurable_fit,
  ``Path.mixedEvent_measurable_fit, ``Path.rawEvent_measurable, ``Path.mixedEvent_measurable,
  ``Path.raw_failure_real, ``Path.rate_lipschitz, ``Path.edge_lower, ``Path.edge_diff,
  ``Path.grid_density_uniform, ``Path.grid_density, ``Path.cutoff_transfer, ``Path.vector_apply,
  ``Path.vector_triple, ``Path.failure_bounds, ``Path.fitted_paths_uniform, ``Path.fitted_paths,
  ``Path.posteriorTest_bounds, ``Path.fitted_expect, ``Path.fixed_expect,
  ``Path.fitted_joint_failure_uniform, ``Path.fitted_joint_failure, ``Path.fit_rate,
  ``Path.scale_tendsto_zero, ``Path.fit_eventually, ``Path.restricted_likelihood,
  ``Path.fitted_grid_bound, ``Path.grid_rate, ``Path.pattern_bounds, ``Path.pattern_moments,
  ``Path.tableMass_total, ``Path.tableMass_nonneg, ``Path.tableRate_selected,
  ``Path.tableGraph_away, ``Path.tableMass_row, ``Path.tableGraph_mass, ``Path.tableGraph_avg,
  ``Path.blockMass_total, ``Path.blockMass_nonneg, ``Path.tableGraph_joint,
  ``Path.tree_sign_product, ``Path.sign_average_le, ``Path.edge_product_degrees,
  ``Path.jointMass_cross, ``Path.jointMass_eq_swappedMass, ``Path.jointMass_swap,
  ``Path.jointMass_nonneg, ``Path.jointMass_marginal, ``Path.jointMass_total,
  ``Path.swappedMass_graph, ``Path.swappedMass_total, ``Path.auxiliary_tail,
  ``Path.auxiliary_control, ``Path.Expect_mono, ``Path.Expect_add, ``Path.Expect_const_mul,
  ``Path.Expect_joint, ``Path.Expect_conditional_le, ``Path.swapFactor_pos, ``Path.coordinate_tail,
  ``Path.posteriorRate_bound, ``Path.posteriorRate_mean, ``Path.posteriorRate_bias,
  ``Path.auxiliary_conditional_tail, ``Path.basisEnvelope_nonneg, ``Path.basisEnvelope_measurable,
  ``Path.basisEnvelope_dominates, ``Path.BasisDeletion.centered, ``Path.BasisDeletion.integrable,
  ``Path.uniform_deletion_bound, ``Path.uniform_deletion_tail, ``Path.uniform_polylog_rate,
  ``Path.uniform_deletion_image, ``Path.uniform_swap_tail, ``Path.MainControlled.truncate,
  ``Path.diagonalTerm_truncate_left, ``Path.endpointTerm_truncate_left,
  ``Path.truncateConstant_nonneg, ``Path.endpointTerm_bound, ``Path.vector_inner_closed,
  ``Path.vector_inner_truncate_left_le_div, ``Path.vector_inner_truncate_eq_left,
  ``Path.vector_inner_truncate_left, ``Path.vector_inner_truncate_right,
  ``Path.vector_inner_truncate_both]

-- GraphClustering.Path.Endpoint
private meta def auditBlock81 : Array Name := #[
  ``Path.Endpoint.starProb_hasSum, ``Path.Endpoint.draws_pair, ``Path.Endpoint.starProb_pair,
  ``Path.Endpoint.extra_total, ``Path.Endpoint.extra_nn, ``Path.Endpoint.extra_mean,
  ``Path.Endpoint.incident_card, ``Path.Endpoint.extra_bound, ``Path.Endpoint.givenFlags_one,
  ``Path.Endpoint.pinned_ratio, ``Path.Endpoint.endpoint_error, ``Path.Endpoint.degree_flags,
  ``Path.Endpoint.fixed_coins, ``Path.Endpoint.average_labels, ``Path.Endpoint.pinned_eq,
  ``Path.Endpoint.left_count, ``Path.Endpoint.right_count, ``Path.Endpoint.path_given_error,
  ``Path.Endpoint.path_conditional_error, ``Path.Endpoint.interior_irrelevant,
  ``Path.Endpoint.pinned_pos, ``Path.Endpoint.path_error, ``Path.Endpoint.phi_nn,
  ``Path.Endpoint.summable_P, ``Path.Endpoint.P_bound, ``Path.Endpoint.P_zero,
  ``Path.Endpoint.P_double, ``Path.Endpoint.P_comm, ``Path.Endpoint.P_add,
  ``Path.Endpoint.independent_two, ``Path.Endpoint.rate_avg, ``Path.Endpoint.rate_range,
  ``Path.Endpoint.star_expansion, ``Path.Endpoint.both_range, ``Path.Endpoint.starMass_nonneg,
  ``Path.Endpoint.starMass_sum, ``Path.Endpoint.one_step, ``Path.Endpoint.P_linear,
  ``Path.Endpoint.pair_bound, ``Path.Endpoint.pair_add, ``Path.Endpoint.cross_bound,
  ``Path.Endpoint.pair_linear, ``Path.Endpoint.pair_dummy, ``Path.Endpoint.future_bound,
  ``Path.Endpoint.future_succ, ``Path.Endpoint.draws_succ, ``Path.Endpoint.tensorize]

-- GraphClustering.Path.Pattern.Chain
private meta def auditBlock82 : Array Name := #[
  ``Path.Pattern.Chain.breaks_card, ``Path.Pattern.Chain.mem_segments,
  ``Path.Pattern.Chain.segment_unique, ``Path.Pattern.Chain.segment_exists,
  ``Path.Pattern.Chain.segments_card_le, ``Path.Pattern.Chain.segments_card,
  ``Path.Pattern.Chain.exits_card, ``Path.Pattern.Chain.Word.mem_exits,
  ``Path.Pattern.Chain.distinct_chains, ``Path.Pattern.Chain.name_exceptional,
  ``Path.Pattern.Chain.name_interior, ``Path.Pattern.Chain.name_injective,
  ``Path.Pattern.Chain.Word.to_use, ``Path.Pattern.Chain.path_uses, ``Path.Pattern.Chain.atStep_val,
  ``Path.Pattern.Chain.segment_word, ``Path.Pattern.Chain.ordered,
  ``Path.Pattern.Chain.Word.reverse, ``Path.Pattern.Chain.Word.forward,
  ``Path.Pattern.Chain.Word.of_first_edge, ``Path.Pattern.Chain.Word.of_edge,
  ``Path.Pattern.Chain.Word.overlap]

-- GraphClustering.Path.Pattern
private meta def auditBlock83 : Array Name := #[
  ``Path.Pattern.chainVertices_length, ``Path.Pattern.alphabet_space, ``Path.Pattern.exists_code,
  ``Path.Pattern.code_card, ``Path.Pattern.count_of_suppression,
  ``Path.Pattern.counts_of_suppression, ``Path.Pattern.suppression_of_simple_paths,
  ``Path.Pattern.name_list, ``Path.Pattern.suppression_of_segments, ``Path.Pattern.vertex_labels,
  ``Path.Pattern.simple_length_le, ``Path.Pattern.traversal_bounds,
  ``Path.Pattern.suppression_of_chain_lists, ``Path.Pattern.counts_of_simple_paths,
  ``Path.Pattern.costConstant_ge_one, ``Path.Pattern.embedding_bound, ``Path.Pattern.pattern_cost,
  ``Path.Pattern.pattern_cost_pinned, ``Path.Pattern.Parameters.b_nonneg,
  ``Path.Pattern.propensity_average_le, ``Path.Pattern.sign_average, ``Path.Pattern.average_le,
  ``Path.Pattern.rank_eq, ``Path.Pattern.degree_sum, ``Path.Pattern.prod_degrees,
  ``Path.Pattern.exceptional_card, ``Path.Pattern.degree_budget, ``Path.Pattern.exceptional_degrees,
  ``Path.Pattern.touched_card, ``Path.Pattern.simple_paths_cost, ``Path.Pattern.scaledRate_edge,
  ``Path.Pattern.scaledRate_second, ``Path.Pattern.parameters_of_box, ``Path.Pattern.cap_bounds,
  ``Path.Pattern.parameters_at_cap, ``Path.Pattern.interaction_le_cap, ``Path.Pattern.mark_cost,
  ``Path.Pattern.comparison_inputs, ``Path.Pattern.degree_interior, ``Path.Pattern.sites_card,
  ``Path.Pattern.degree_unmarked, ``Path.Pattern.single_edge, ``Path.Pattern.repeated_edge,
  ``Path.Pattern.marked_edge, ``Path.Pattern.product_split, ``Path.Pattern.abs_product_bound,
  ``Path.Pattern.edgeFactor_le, ``Path.Pattern.walkMoment_eq, ``Path.Pattern.walkMoment_le,
  ``Path.Pattern.walkMoment_family, ``Path.Pattern.repeatedUnmarked_subset,
  ``Path.Pattern.mem_repeatedUnmarked, ``Path.Pattern.walk_edge_bound, ``Path.Pattern.EdgeBound.mix]

-- GraphClustering.Path.Tree
private meta def auditBlock84 : Array Name := #[
  ``Path.Tree.expense_bound, ``Path.Tree.avg_bound, ``Path.Tree.line_connected,
  ``Path.Tree.line_product, ``Path.Tree.factor_mean, ``Path.Tree.avg_independent,
  ``Path.Tree.slot_product, ``Path.Tree.signs_telescope, ``Path.Tree.weight_flags,
  ``Path.Tree.actual_average, ``Path.Tree.mask_bound, ``Path.Tree.treeLength_eq,
  ``Path.Tree.replacement, ``Path.Tree.tree_approx, ``Path.Tree.ends_bound,
  ``Path.Tree.poisson_bound, ``Path.Tree.poisson_full, ``Path.Tree.cap_pos,
  ``Path.Tree.actual_error, ``Path.Tree.residual_ends, ``Path.Tree.tilted_exact,
  ``Path.Tree.edge_error, ``Path.Tree.lossCost_nonneg, ``Path.Tree.length_error,
  ``Path.Tree.edgeP_range, ``Path.Tree.proxy_control, ``Path.Tree.lost_powers,
  ``Path.Tree.treeDiagonal_error, ``Path.Tree.tree_contribution, ``Path.Tree.tilt_error,
  ``Path.Tree.treePiece_joint, ``Path.Tree.treeLength_joint, ``Path.Tree.treeObservable_joint,
  ``Path.Tree.treeObservable_mean, ``Path.Tree.joint_sum, ``Path.Tree.joint_mul,
  ``Path.Tree.joint_div, ``Path.Tree.joint_add, ``Path.Tree.joint_congr, ``Path.Tree.unpin_graph,
  ``Path.Tree.bit_sort, ``Path.Tree.flag_centered, ``Path.Tree.flag_product,
  ``Path.Tree.sum_segments, ``Path.Tree.treeObservable_open, ``Path.Tree.treeObservable_trace]

-- GraphClustering.Path.Walk
private meta def auditBlock85 : Array Name := #[
  ``Path.Walk.auxAt_measurable, ``Path.Walk.lbl_measurable, ``Path.Walk.auxRowLaw_prob,
  ``Path.Walk.auxLaw_prob, ``Path.Walk.auxLaw_support, ``Path.Walk.cell_measurable,
  ``Path.Walk.cell_iff, ``Path.Walk.sum_cell_restrict, ``Path.Walk.cellMass_eq_prod,
  ``Path.Walk.cellRowMass_nonneg, ``Path.Walk.cellMass_nonneg, ``Path.Walk.cellMass_zero,
  ``Path.Walk.cellRow_law, ``Path.Walk.auxAt_map_cell, ``Path.Walk.auxAt_preserving,
  ``Path.Walk.auxAt_support, ``Path.Walk.draw_integral_cell, ``Path.Walk.draw_integral,
  ``Path.Walk.Budget.bound, ``Path.Walk.Budget.cyclic, ``Path.Walk.Cost.size_bound,
  ``Path.Walk.Cost.avg_upper, ``Path.Walk.tuple_cost, ``Path.Walk.walk_sums,
  ``Path.Walk.signSqrt_measurable, ``Path.Walk.connector_measurable, ``Path.Walk.W_measurable,
  ``Path.Walk.Wdeleted_measurable, ``Path.Walk.Wraw_measurable, ``Path.Walk.delta_measurable,
  ``Path.Walk.signSqrt_abs_le, ``Path.Walk.connector_abs_le, ``Path.Walk.flag_abs_le,
  ``Path.Walk.W_abs_le, ``Path.Walk.Wdeleted_abs_le, ``Path.Walk.delta_abs_le,
  ``Path.Walk.coeff_abs_le, ``Path.Walk.Wraw_abs_le, ``Path.Walk.Linked.iff_path,
  ``Path.Walk.Linked.connected, ``Path.Walk.Linked.good_none, ``Path.Walk.selected_present,
  ``Path.Walk.indicator_selected, ``Path.Walk.Linked.good_selected, ``Path.Walk.side_mem_ends,
  ``Path.Walk.start_mem_ends, ``Path.Walk.stop_mem_ends, ``Path.Walk.W_local,
  ``Path.Walk.Wdeleted_local, ``Path.Walk.delta_local, ``Path.Walk.Wraw_local,
  ``Path.Walk.W_eq_Wdeleted_of_absent, ``Path.Walk.delta_zero, ``Path.Walk.Wraw_zero,
  ``Path.Walk.delta_sum, ``Path.Walk.element_sub_erased, ``Path.Walk.delta_controlled,
  ``Path.Walk.Wraw_controlled, ``Path.Walk.estimates, ``Path.Walk.ends_row,
  ``Path.Walk.extra_joinMask, ``Path.Walk.edges_row, ``Path.Walk.verts_rows, ``Path.Walk.good_rows,
  ``Path.Walk.indicator_rows, ``Path.Walk.integrated, ``Path.Walk.leadingOpen_bound,
  ``Path.Walk.leadingTrace_bound, ``Path.Walk.leading_bounds, ``Path.Walk.cutoff_fits,
  ``Path.Walk.bounded_controlled, ``Path.Walk.loading_controlled,
  ``Path.Walk.leadingConstant_nonneg, ``Path.Walk.leading_tree_bound,
  ``Path.Walk.leadingOpen_measurable, ``Path.Walk.leadingOpen_integrable,
  ``Path.Walk.leadingTrace_measurable, ``Path.Walk.leadingTrace_integrable,
  ``Path.Walk.posterior_leadingTrace, ``Path.Walk.posterior_leadingOpen,
  ``Path.Walk.leadingTrace_integral, ``Path.Walk.leadingOpen_integral,
  ``Path.Walk.comparison_integrable, ``Path.Walk.integral_comparison, ``Path.Walk.posterior_roots,
  ``Path.Walk.loss_at, ``Path.Walk.loss_all, ``Path.Walk.avg_walkExpectation,
  ``Path.Walk.statistic_expansion, ``Path.Walk.element_expansion,
  ``Path.Walk.erasedElement_expansion, ``Path.Walk.difference_expansion,
  ``Path.Walk.functional_expansion, ``Path.Walk.raw_segments, ``Path.Walk.factor_segments,
  ``Path.Walk.partFactorAt_segments, ``Path.Walk.statistic_integrable, ``Path.Walk.means_at,
  ``Path.Walk.means_of_budget, ``Path.Walk.statistic_measurable,
  ``Path.Walk.comparison_sampler_integral, ``Path.Walk.statistic_integral_poly,
  ``Path.Walk.open_mean_exact, ``Path.Walk.statistic_mean_bound, ``Path.Walk.trace_mean_residual,
  ``Path.Walk.mean_bounds, ``Path.Walk.walk_moments, ``Path.Walk.controlled_local,
  ``Path.Walk.mu_eq_zero, ``Path.Walk.coeff_integrable, ``Path.Walk.controlled_rows,
  ``Path.Walk.poly_rows, ``Path.Walk.poly_pow, ``Path.Walk.moment_poly, ``Path.Walk.same_refl,
  ``Path.Walk.Same.symm, ``Path.Walk.Same.trans, ``Path.Walk.Same.total_eq, ``Path.Walk.fiber_cost,
  ``Path.Walk.Connected.verts_le, ``Path.Walk.excess_le, ``Path.Walk.same_card_free,
  ``Path.Walk.same_card, ``Path.Walk.seg_eq_of_list, ``Path.Walk.Same.relabel,
  ``Path.Walk.relabelEdge_edge, ``Path.Walk.relabelSeg_side, ``Path.Walk.relabelSeg_step,
  ``Path.Walk.verts_image, ``Path.Walk.traversed_image, ``Path.Walk.extra_image,
  ``Path.Walk.edges_image, ``Path.Walk.Same.verts_card, ``Path.Walk.Same.edges_card,
  ``Path.Walk.Same.excess_eq, ``Path.Walk.Budget.mono, ``Path.Walk.three, ``Path.Walk.start_revSeg,
  ``Path.Walk.stop_revSeg, ``Path.Walk.revSeg_revSeg, ``Path.Walk.weight_revSeg,
  ``Path.Walk.coeff_revSeg, ``Path.Walk.nonmatched_excess, ``Path.Walk.Controlled.traceResidual,
  ``Path.Walk.traceResidual_support, ``Path.Walk.poly_trace_split, ``Path.Walk.poly_matched,
  ``Path.Walk.poly_trace, ``Path.Walk.poly_open]

-- GraphClustering.Path.Walk.Cost
private meta def auditBlock86 : Array Name := #[
  ``Path.Walk.Cost.raw_route, ``Path.Walk.Cost.route_coverage, ``Path.Walk.Cost.added_marked,
  ``Path.Walk.Cost.edge_place, ``Path.Walk.Cost.added_image, ``Path.Walk.Cost.indicator_product,
  ``Path.Walk.Cost.centered_step, ``Path.Walk.Cost.weight_product, ``Path.Walk.Cost.coverage,
  ``Path.Walk.Cost.step_mem, ``Path.Walk.Cost.path_edge, ``Path.Walk.Cost.connected,
  ``Path.Walk.Cost.unmarked_degree, ``Path.Walk.Cost.raw_inj, ``Path.Walk.Cost.mem_support,
  ``Path.Walk.Cost.mem_marks, ``Path.Walk.Cost.mem_added, ``Path.Walk.Cost.mem_path,
  ``Path.Walk.Cost.endpoints, ``Path.Walk.Cost.end_marked, ``Path.Walk.Cost.marks_card,
  ``Path.Walk.Cost.edge_order, ``Path.Walk.Cost.step_lt, ``Path.Walk.Cost.edges_lt,
  ``Path.Walk.Cost.support_lt, ``Path.Walk.Cost.edge_vertices, ``Path.Walk.Cost.support_image,
  ``Path.Walk.Cost.support_card, ``Path.Walk.Cost.rank_support]

-- GraphClustering.Path.Walk.Counting
private meta def auditBlock87 : Array Name := #[
  ``Path.Walk.Counting.Representatives.suppression, ``Path.Walk.Counting.Representatives.counts,
  ``Path.Walk.Counting.representatives_exist, ``Path.Walk.Counting.Recognized.same,
  ``Path.Walk.Counting.Representatives.read_eq, ``Path.Walk.Counting.Representatives.partition,
  ``Path.Walk.Counting.Representatives.partition_all,
  ``Path.Walk.Counting.Representatives.partition_cycles, ``Path.Walk.Counting.scale_pos,
  ``Path.Walk.Counting.scale_le, ``Path.Walk.Counting.fiber_nonneg,
  ``Path.Walk.Counting.Representatives.normalized]

-- GraphClustering.LocalLaw.Population
private meta def auditBlock88 : Array Name := #[
  ``LocalLaw.Population.mean_eq, ``LocalLaw.Population.moments, ``LocalLaw.Population.covariance_eq,
  ``LocalLaw.Population.graph_level, ``LocalLaw.Population.raw_product,
  ``LocalLaw.Population.common_box, ``LocalLaw.Population.edge_probability,
  ``LocalLaw.Population.calibration]

-- GraphClustering.Pressure
private meta def auditBlock89 : Array Name := #[
  ``Pressure.slope_pos, ``Pressure.endpoint_sum, ``Pressure.upper_sum, ``Pressure.q_sum,
  ``Pressure.slope_ratio, ``Pressure.major_sum, ``Pressure.postMean_le,
  ``Pressure.PairParams.positive, ``Pressure.choose_cut, ``Pressure.postMean_le_mesh,
  ``Pressure.retained_bound, ``Pressure.cut_exists, ``Pressure.truncate_sum, ``Pressure.truncation,
  ``Pressure.scale_ge, ``Pressure.LoadingPair.gamma, ``Pressure.load_at, ``Pressure.ratio_scale,
  ``Pressure.Coeff.bounded_mono, ``Pressure.cross_bounds, ``Pressure.exponent_bound,
  ``Pressure.deriv_upper, ``Pressure.compare_curve, ``Pressure.line_bound, ``Pressure.tail_slope,
  ``Pressure.below_line, ``Pressure.above_line, ``Pressure.pressure_degree, ``Pressure.deriv_poly,
  ``Pressure.penalty_pos, ``Pressure.deriv_penalty, ``Pressure.deriv_u, ``Pressure.deriv_energy,
  ``Pressure.energy_slope, ``Pressure.pairedMesh_eq, ``Pressure.balanced_of_signs,
  ``Pressure.meshCost_pos, ``Pressure.mesh_domination, ``Pressure.first_bounds,
  ``Pressure.second_bounds, ``Pressure.kernel_one, ``Pressure.e_bound, ``Pressure.cross_load,
  ``Pressure.height_pos, ``Pressure.absorb, ``Pressure.integrated_le, ``Pressure.pressure_mesh,
  ``Pressure.stub_card, ``Pressure.sum_stub, ``Pressure.size_cast, ``Pressure.paired_eq,
  ``Pressure.postMean_paired, ``Pressure.integrated_nonneg, ``Pressure.paired_measurable,
  ``Pressure.postMean_sum, ``Pressure.postMean_add, ``Pressure.postMean_mesh, ``Pressure.even_succ,
  ``Pressure.odd_succ, ``Pressure.poly_succ, ``Pressure.poly_nonneg, ``Pressure.poly_pos,
  ``Pressure.top_nonneg, ``Pressure.odd_bound, ``Pressure.top_bound, ``Pressure.scalar_tangent,
  ``Pressure.dlog_bound, ``Pressure.mark_support, ``Pressure.given_support, ``Pressure.given_prob,
  ``Pressure.integral_given, ``Pressure.given_laws, ``Pressure.given_same_laws,
  ``Pressure.mark_integrable, ``Pressure.Close.apply, ``Pressure.Close.zero, ``Pressure.Good.error,
  ``Pressure.Good.square, ``Pressure.envelope_pos, ``Pressure.sample_pressure,
  ``Pressure.mono_nonneg, ``Pressure.mono_integrable, ``Pressure.mono_average,
  ``Pressure.base_nonneg, ``Pressure.post_nonneg, ``Pressure.post_sum, ``Pressure.site_integral,
  ``Pressure.monoProd_integrable, ``Pressure.prod_integral, ``Pressure.monoProd_nonneg,
  ``Pressure.postMean_prod, ``Pressure.even_abs, ``Pressure.tiltD_bounds, ``Pressure.tiltF_bounds,
  ``Pressure.selfCoeff_bounds, ``Pressure.self_load, ``Pressure.term_step, ``Pressure.series_odd,
  ``Pressure.series_even, ``Pressure.cross_kernel, ``Pressure.u_bounds, ``Pressure.u_coeff,
  ``Pressure.square_loss_bound, ``Pressure.upper_bound, ``Pressure.major_bound,
  ``Pressure.signed_nonneg, ``Pressure.signed_abs, ``Pressure.site_abs, ``Pressure.ratio_bounds,
  ``Pressure.site_eq, ``Pressure.poly_split, ``Pressure.site_bound]

-- GraphClustering.Degree.ProfileRecovery
private meta def auditBlock90 : Array Name := #[
  ``Degree.ProfileRecovery.mem_domain, ``Degree.ProfileRecovery.domain_spec,
  ``Degree.ProfileRecovery.compact_domain, ``Degree.ProfileRecovery.uniform_inverse,
  ``Degree.ProfileRecovery.scaledQ_encode, ``Degree.ProfileRecovery.scale_encode,
  ``Degree.ProfileRecovery.r_pos, ``Degree.ProfileRecovery.size_pos,
  ``Degree.ProfileRecovery.edge_diag, ``Degree.ProfileRecovery.edge_ne,
  ``Degree.ProfileRecovery.signal_encode, ``Degree.ProfileRecovery.pathRatio_encode,
  ``Degree.ProfileRecovery.decode_encode, ``Degree.ProfileRecovery.decode_profile,
  ``Degree.ProfileRecovery.smooth_decode]

-- GraphClustering.Recovery
private meta def auditBlock91 : Array Name := #[
  ``Recovery.by_sections, ``Recovery.signal_choice, ``Recovery.signed_size,
  ``Recovery.strong_projection, ``Recovery.centered_m, ``Recovery.centered_prob,
  ``Recovery.align_meas, ``Recovery.classify_meas, ``Recovery.decide_meas, ``Recovery.badPair_meas,
  ``Recovery.aligned_meas, ``Recovery.align_probability, ``Recovery.classify_error,
  ``Recovery.conditional_error, ``Recovery.missSet_meas, ``Recovery.fix_seed,
  ``Recovery.measurable_many, ``Recovery.many_loads, ``Recovery.angular_gain,
  ``Recovery.large_density, ``Recovery.small_density, ``Recovery.bad_moment, ``Recovery.payoff_meas,
  ``Recovery.reward_det, ``Recovery.deterministic_mean, ``Recovery.proposition1_i_population,
  ``Recovery.range_flat, ``Recovery.window_flat, ``Recovery.joint_flat_le, ``Recovery.gram_real,
  ``Recovery.gram, ``Recovery.move_integral, ``Recovery.mass_sum, ``Recovery.angle_sum,
  ``Recovery.abs_dot_le, ``Recovery.overlap_nonneg, ``Recovery.overlap_le, ``Recovery.good_label,
  ``Recovery.signL_meas, ``Recovery.signL_total, ``Recovery.good_other, ``Recovery.pairCase_sum,
  ``Recovery.tail_int, ``Recovery.tail_meas, ``Recovery.beta_small, ``Recovery.exponential_small,
  ``Recovery.reward_meas, ``Recovery.prob_sum, ``Recovery.reward_le, ``Recovery.gram_reward,
  ``Recovery.payoff_le, ``Recovery.overlap_bound, ``Recovery.bad_valid, ``Recovery.interaction_one,
  ``Recovery.small_mass, ``Recovery.quadCost_pos, ``Recovery.exponent_le, ``Recovery.tilt_bound,
  ``Recovery.table_integral, ``Recovery.replace_meas, ``Recovery.replace_section,
  ``Recovery.replace_preserving, ``Recovery.error_meas, ``Recovery.errors_at, ``Recovery.outer_draw,
  ``Recovery.raw_guarantee, ``Recovery.recovery_rules, ``Recovery.projection_preserving,
  ``Recovery.remove_lp_preserving, ``Recovery.signed_rows, ``Recovery.prediction_lower,
  ``Recovery.predict_tail, ``Recovery.vote_measurable, ``Recovery.abs_vote, ``Recovery.vote_mem,
  ``Recovery.vote_var, ``Recovery.vote_mean, ``Recovery.vote_zero, ``Recovery.vote_pos,
  ``Recovery.measurable_ballots, ``Recovery.ballots_control, ``Recovery.ballots_low,
  ``Recovery.bias_mean, ``Recovery.measurable_positive, ``Recovery.bit_mul_value,
  ``Recovery.aligned_vote, ``Recovery.orientation_abs, ``Recovery.measurable_predict,
  ``Recovery.projected_feature, ``Recovery.projected_bias, ``Recovery.split_meas,
  ``Recovery.split_sq, ``Recovery.split_addr, ``Recovery.split_preserving, ``Recovery.scaled_signal,
  ``Recovery.split_signal, ``Recovery.feature_operator, ``Recovery.choice_true, ``Recovery.true_law,
  ``Recovery.nonneg_graph, ``Recovery.hit_bounds, ``Recovery.graphX_form, ``Recovery.ready_of_hit,
  ``Recovery.clipping_level, ``Recovery.good_weights, ``Recovery.no_recovery,
  ``Recovery.proposition1_i, ``Recovery.success_distance, ``Recovery.proposition1_ii]

-- GraphClustering.Reference
private meta def auditBlock92 : Array Name := #[
  ``Reference.move_sum, ``Reference.move_post, ``Reference.post_bound, ``Reference.auxiliary_sum,
  ``Reference.double_move, ``Reference.jointMean_le, ``Reference.quadratic,
  ``Reference.absent_bound, ``Reference.ratio_nonneg, ``Reference.ratio_le, ``Reference.Range.self,
  ``Reference.Range.box, ``Reference.Range.mean_lower, ``Reference.Range.cap_le,
  ``Reference.Range.valid, ``Reference.Partners.product, ``Reference.Range.admissible,
  ``Reference.Partners.admissible, ``Reference.Partners.subcritical, ``Reference.Partners.bounds_J,
  ``Reference.Partners.positive_J, ``Reference.read_word, ``Reference.word_injective,
  ``Reference.shows_iff, ``Reference.shows_unique, ``Reference.shows_count, ``Reference.shows_hist,
  ``Reference.word_count, ``Reference.hist_project, ``Reference.simpleAvg_nonneg,
  ``Reference.simpleAvg_zero, ``Reference.simpleAvg_count, ``Reference.word_le,
  ``Reference.simpleAvg_le, ``Reference.simpleAvg_sum, ``Reference.productMass_pos,
  ``Reference.productMass_one, ``Reference.normalizer_bounds, ``Reference.dProb_nonneg,
  ``Reference.dProb_sum, ``Reference.dProb_eq, ``Reference.degree_even, ``Reference.pairs_eq,
  ``Reference.pairs_degree, ``Reference.graphProb_nonneg, ``Reference.upper_edge,
  ``Reference.degree_sum_edges, ``Reference.degree_order, ``Reference.degree_prod,
  ``Reference.hist_word, ``Reference.sum_all, ``Reference.half_sum, ``Reference.omitted_sum,
  ``Reference.absent_exp, ``Reference.diagonal, ``Reference.present_cost,
  ``Reference.interaction_eq, ``Reference.factors_present, ``Reference.coin_factor,
  ``Reference.posterior_cancel, ``Reference.factorial_cancel, ``Reference.graph_factor,
  ``Reference.exp_fraction, ``Reference.exp_odd, ``Reference.matchings_pos,
  ``Reference.matchings_succ, ``Reference.odd_bnd, ``Reference.matchings_bnd,
  ``Reference.matchings_scaled, ``Reference.matchings_window, ``Reference.eventually_root,
  ``Reference.eventually_large, ``Reference.Large.regime, ``Reference.Large.ready,
  ``Reference.empirical_measurable, ``Reference.Large.window, ``Reference.Large.probability,
  ``Reference.uniformCost_pos, ``Reference.condition, ``Reference.graphMean_le,
  ``Reference.graphProb_sum, ``Reference.graphProb_pos, ``Reference.reference_prob,
  ``Reference.surplus_pos, ``Reference.Range.phi, ``Reference.Range.phi_one,
  ``Reference.Range.strength_sq, ``Reference.Range.level_pos, ``Reference.gap_self,
  ``Reference.Partners.unit_gap, ``Reference.Partners.product_id, ``Reference.Partners.prodS_nonneg,
  ``Reference.Partners.strength_le, ``Reference.vertex_one, ``Reference.mass_one_lower,
  ``Reference.lowerJ_pos, ``Reference.endpoint_lower, ``Reference.post_ratio,
  ``Reference.admissible_pair, ``Reference.graphCost_pos, ``Reference.Ready.restricted,
  ``Reference.joint_bound, ``Reference.slopeMax_pos, ``Reference.lossMin_pos,
  ``Reference.curveMin_pos, ``Reference.heightMax_pos, ``Reference.Partners.tangent_lower,
  ``Reference.Partners.tangent_upper, ``Reference.Partners.tangent_pos,
  ``Reference.Partners.loss_lower, ``Reference.Partners.height_upper,
  ``Reference.Partners.pairParams, ``Reference.weighted_le, ``Reference.window_ratio,
  ``Reference.window_pass, ``Reference.same_D, ``Reference.graphMult_le,
  ``Reference.weighted_vanish, ``Reference.weighted_restrict, ``Reference.edge_swap,
  ``Reference.edgeProd_word, ``Reference.edgeProd_pos, ``Reference.mass_nonneg,
  ``Reference.simpleAvg_prod, ``Reference.pairAvg_nonneg]

-- GraphClustering.BoundaryRisk
private meta def auditBlock93 : Array Name := #[
  ``BoundaryRisk.cube_pair, ``BoundaryRisk.sharp_family, ``BoundaryRisk.fixed,
  ``BoundaryRisk.network_pair, ``BoundaryRisk.overlap, ``BoundaryRisk.separation_ready,
  ``BoundaryRisk.cutoff_ready, ``BoundaryRisk.fixed_surcharge, ``BoundaryRisk.pair_integral,
  ``BoundaryRisk.network_trace, ``BoundaryRisk.gap_swap, ``BoundaryRisk.penalty_rate,
  ``BoundaryRisk.integrated, ``BoundaryRisk.small_failure, ``BoundaryRisk.afford,
  ``BoundaryRisk.restricted, ``BoundaryRisk.time_ready, ``BoundaryRisk.early_time,
  ``BoundaryRisk.later_time, ``BoundaryRisk.early_tail, ``BoundaryRisk.early_power,
  ``BoundaryRisk.early_price, ``BoundaryRisk.late_price, ``BoundaryRisk.last_price,
  ``BoundaryRisk.refined]

-- GraphClustering.RiskIntervals
private meta def auditBlock94 : Array Name := #[
  ``RiskIntervals.split_charge, ``RiskIntervals.choose_tolerance, ``RiskIntervals.small_total,
  ``RiskIntervals.horizon_quarter, ``RiskIntervals.last_exponent, ``RiskIntervals.last_small,
  ``RiskIntervals.time_inf, ``RiskIntervals.negligible, ``RiskIntervals.last_budget,
  ``RiskIntervals.cutoff_zero, ``RiskIntervals.critical_summable, ``RiskIntervals.critical_term,
  ``RiskIntervals.small_series]

-- GraphClustering.RiskRetained
private meta def auditBlock95 : Array Name := #[
  ``RiskRetained.score_match, ``RiskRetained.measurable_stay, ``RiskRetained.grid_transfer,
  ``RiskRetained.grid_bound, ``RiskRetained.compare_horizon, ``RiskRetained.costs,
  ``RiskRetained.conditional, ``RiskRetained.integrate, ``RiskRetained.retained,
  ``RiskRetained.excluded]

-- GraphClustering.RowStats
private meta def auditBlock96 : Array Name := #[
  ``RowStats.sample_meas, ``RowStats.Bound.sample_moment, ``RowStats.measurable_output,
  ``RowStats.average_error, ``RowStats.Bound.weaken, ``RowStats.Bound.scale, ``RowStats.Bound.move,
  ``RowStats.Bound.map, ``RowStats.pool, ``RowStats.pool_right, ``RowStats.sig_sq,
  ``RowStats.energy, ``RowStats.fixed_mean, ``RowStats.mix_sq, ``RowStats.mix_weight,
  ``RowStats.range_degree, ``RowStats.range_nu, ``RowStats.range_gain, ``RowStats.range_price,
  ``RowStats.uniform_regime, ``RowStats.denominators, ``RowStats.simple_avg, ``RowStats.finite_sum,
  ``RowStats.mark_avg, ``RowStats.marked_edge, ``RowStats.marked_degree, ``RowStats.degree_square,
  ``RowStats.coeff_pos, ``RowStats.price_pos, ``RowStats.combined_cost, ``RowStats.direction_bound,
  ``RowStats.coord, ``RowStats.two_coord, ``RowStats.pair_coord, ``RowStats.degree_sum,
  ``RowStats.term_mean, ``RowStats.expected, ``RowStats.star_total, ``RowStats.degree_eq,
  ``RowStats.squared, ``RowStats.total_bound, ``RowStats.ratio_sq, ``RowStats.density_bound,
  ``RowStats.plain_bound, ``RowStats.linked_bound, ``RowStats.he_two, ``RowStats.he_lp,
  ``RowStats.he_var, ``RowStats.centered_bound, ``RowStats.measurable_excess,
  ``RowStats.excess_bound, ``RowStats.length_bound, ``RowStats.graph_meas, ``RowStats.graph_int,
  ``RowStats.graph_expect, ``RowStats.load_int, ``RowStats.load_expect, ``RowStats.load_one,
  ``RowStats.marked_one, ``RowStats.degree_first, ``RowStats.degree_second, ``RowStats.rowSum_meas,
  ``RowStats.draw_prob, ``RowStats.one_prob, ``RowStats.row_bound, ``RowStats.degrees_sum,
  ``RowStats.degrees_sq, ``RowStats.weighted_sum, ``RowStats.unweighted_sum,
  ``RowStats.observed_graph, ``RowStats.moves, ``RowStats.product_error, ``RowStats.abs_error,
  ``RowStats.triple_sq, ``RowStats.report_error, ``RowStats.unpack_meas, ``RowStats.estimate_meas,
  ``RowStats.deterministic_loss, ``RowStats.risk, ``RowStats.subcritical_upper]

-- GraphClustering.SearchLimit
private meta def auditBlock97 : Array Name := #[
  ``SearchLimit.prefix_count, ``SearchLimit.error_zero, ``SearchLimit.matched_prefixes,
  ``SearchLimit.centered_comparison, ``SearchLimit.pure_comparison, ``SearchLimit.pure_first,
  ``SearchLimit.pure_tight, ``SearchLimit.uniform_tail, ``SearchLimit.smooth_continuous,
  ``SearchLimit.smooth_brownian, ``SearchLimit.pre_brownian, ``SearchLimit.brownian,
  ``SearchLimit.failure_meas, ``SearchLimit.Matched.measurable, ``SearchLimit.Matched.bracket,
  ``SearchLimit.Limit.uniform, ``SearchLimit.Limit.uniform_strict, ``SearchLimit.fixed_threshold,
  ``SearchLimit.upper_negligible, ``SearchLimit.upper_uniform, ``SearchLimit.lower_uniform,
  ``SearchLimit.pad_meas, ``SearchLimit.pad_eq, ``SearchLimit.draw_law, ``SearchLimit.gap_meas,
  ``SearchLimit.stat_max, ``SearchLimit.stat_gap, ``SearchLimit.Statistic.draw_eq,
  ``SearchLimit.Limit.grid_tail, ``SearchLimit.chance_zero, ``SearchLimit.chance_continuous,
  ``SearchLimit.first_limit, ``SearchLimit.gap_limit, ``SearchLimit.step_pos,
  ``SearchLimit.step_next, ``SearchLimit.allowance_sum, ``SearchLimit.rate_small,
  ``SearchLimit.bound_sum, ``SearchLimit.upper_increment, ``SearchLimit.increment,
  ``SearchLimit.grid_bound_sum, ``SearchLimit.eventually_avoid, ``SearchLimit.index_lt,
  ``SearchLimit.snap_close, ``SearchLimit.snap_pair, ``SearchLimit.ae_snap, ``SearchLimit.ae_good,
  ``SearchLimit.clock_range, ``SearchLimit.score_matched, ``SearchLimit.score_ahead,
  ``SearchLimit.score_tight, ``SearchLimit.maximum_eq, ``SearchLimit.maximum_meas,
  ``SearchLimit.maximum_congr, ``SearchLimit.maximum_mul, ``SearchLimit.maximum_close,
  ``SearchLimit.nearby, ``SearchLimit.maximum_limit, ``SearchLimit.vectorSum_meas,
  ``SearchLimit.vectorSum_close, ``SearchLimit.prefix_match, ``SearchLimit.prefix_match_both,
  ``SearchLimit.Matched.push, ``SearchLimit.residual_zero, ``SearchLimit.residual_meas,
  ``SearchLimit.zero_prefix, ``SearchLimit.zero_hyp, ``SearchLimit.residual_matched,
  ``SearchLimit.residual_upper, ``SearchLimit.first_tail, ``SearchLimit.first_start,
  ``SearchLimit.first_tail_continuous, ``SearchLimit.first_tail_top, ``SearchLimit.first_window,
  ``SearchLimit.first_uniform, ``SearchLimit.outside_le, ``SearchLimit.tight_uniform,
  ``SearchLimit.floor_scale, ``SearchLimit.upper_scale, ``SearchLimit.lower_scale,
  ``SearchLimit.start_scale, ``SearchLimit.last_scale, ``SearchLimit.AtScale.succ,
  ``SearchLimit.AtScale.lt, ``SearchLimit.AtScale.scaled_limit, ``SearchLimit.scaled_mono,
  ``SearchLimit.approximate, ``SearchLimit.upper_split_range, ``SearchLimit.lower_split_range,
  ``SearchLimit.norm_inf, ``SearchLimit.log_small, ``SearchLimit.rounded_scale,
  ``SearchLimit.early_subset, ``SearchLimit.early_winner_bound]

-- GraphClustering.ShortGaussian
private meta def auditBlock98 : Array Name := #[
  ``ShortGaussian.time_step, ``ShortGaussian.penalty_small, ``ShortGaussian.price_sum,
  ``ShortGaussian.penalty_price, ``ShortGaussian.card_price, ``ShortGaussian.budget_nonneg,
  ``ShortGaussian.total_price, ``ShortGaussian.compare_eq, ``ShortGaussian.noise_law,
  ``ShortGaussian.compare_law, ``ShortGaussian.compare_cov, ``ShortGaussian.comparison_range,
  ``ShortGaussian.comparison_regular, ``ShortGaussian.prefix_eq, ``ShortGaussian.mistake_measurable,
  ``ShortGaussian.threshold_pos, ``ShortGaussian.summed, ``ShortGaussian.mistake_cover,
  ``ShortGaussian.mistake_bound, ``ShortGaussian.paired_law, ``ShortGaussian.split_bound,
  ``ShortGaussian.read_law, ``ShortGaussian.anti, ``ShortGaussian.tail, ``ShortGaussian.path_bound,
  ``ShortGaussian.path_law, ``ShortGaussian.Regular.compare, ``ShortGaussian.Regular.low_le,
  ``ShortGaussian.riskFactor_nonneg, ``ShortGaussian.Regular.bad_le, ``ShortGaussian.bad_measurable,
  ``ShortGaussian.bad_cases, ``ShortGaussian.union_bound, ``ShortGaussian.weight_nonneg,
  ``ShortGaussian.weight_summable, ``ShortGaussian.arithmetic, ``ShortGaussian.slice_bound,
  ``ShortGaussian.bad_bound]

-- GraphClustering.ShortSearch
private meta def auditBlock99 : Array Name := #[
  ``ShortSearch.rate_add, ``ShortSearch.average, ``ShortSearch.profile_mistake,
  ``ShortSearch.conditional, ``ShortSearch.mixed, ``ShortSearch.certain_window,
  ``ShortSearch.selection, ``ShortSearch.distance_eq, ``ShortSearch.accuracy,
  ``ShortSearch.graph_bound, ``ShortSearch.divisor_large, ``ShortSearch.divisor_pos,
  ``ShortSearch.stop_bound, ``ShortSearch.stop_le_log, ``ShortSearch.stop_scale,
  ``ShortSearch.power_le, ``ShortSearch.stop_eventually, ``ShortSearch.small_power,
  ``ShortSearch.error_bound, ``ShortSearch.error_limit, ``ShortSearch.count_le,
  ``ShortSearch.size_eventually, ``ShortSearch.rate_eventually, ``ShortSearch.level_mem,
  ``ShortSearch.entry_mem, ``ShortSearch.level_card, ``ShortSearch.level_valid,
  ``ShortSearch.card_valid, ``ShortSearch.witnesses, ``ShortSearch.hyp_valid,
  ``ShortSearch.total_eq, ``ShortSearch.slack_nonneg, ``ShortSearch.log_nonnegative,
  ``ShortSearch.farMean_nonneg, ``ShortSearch.farMean_bound, ``ShortSearch.far, ``ShortSearch.close,
  ``ShortSearch.combine, ``ShortSearch.finite_search, ``ShortSearch.clip_le,
  ``ShortSearch.clip_error, ``ShortSearch.covariance_le, ``ShortSearch.empty_output,
  ``ShortSearch.measurable_report, ``ShortSearch.measurable_profile,
  ``ShortSearch.measurable_estimate, ``ShortSearch.measurable_distance,
  ``ShortSearch.measurable_deviation, ``ShortSearch.measurable_inaccurate,
  ``ShortSearch.measurable_selected, ``ShortSearch.output_le, ``ShortSearch.rule_bound,
  ``ShortSearch.value_measurable, ``ShortSearch.report_measurable, ``ShortSearch.dominates,
  ``ShortSearch.chosen, ``ShortSearch.pick_measurable, ``ShortSearch.pick_empty,
  ``ShortSearch.pick_wins]

-- GraphClustering.Spike.Spectrum
private meta def auditBlock100 : Array Name := #[
  ``Spike.Spectrum.sandwich_form, ``Spike.Spectrum.sandwich_sym, ``Spike.Spectrum.sandwich_norm,
  ``Spike.Spectrum.column_form, ``Spike.Spectrum.projected_shift, ``Spike.Spectrum.weighted_shift,
  ``Spike.Spectrum.shifted_decomp, ``Spike.Spectrum.weighted_cont, ``Spike.Spectrum.projected_cont,
  ``Spike.Spectrum.projected_kill, ``Spike.Spectrum.projected_eq, ``Spike.Spectrum.projected_erase,
  ``Spike.Spectrum.projected_eval, ``Spike.Spectrum.projected_norm, ``Spike.Spectrum.projected_adj,
  ``Spike.Spectrum.projected_omit, ``Spike.Spectrum.prior_cont, ``Spike.Spectrum.prior_erase,
  ``Spike.Spectrum.rowForm_eq, ``Spike.Spectrum.rowLinear_eq, ``Spike.Spectrum.diag_C,
  ``Spike.Spectrum.diag_J, ``Spike.Spectrum.C_trace, ``Spike.Spectrum.C_second,
  ``Spike.Spectrum.C_form, ``Spike.Spectrum.C_trace_nonneg, ``Spike.Spectrum.C_trace_le,
  ``Spike.Spectrum.omega_nonneg, ``Spike.Spectrum.omega_le, ``Spike.Spectrum.omega_cancel,
  ``Spike.Spectrum.J_norm, ``Spike.Spectrum.J_square, ``Spike.Spectrum.J_weight,
  ``Spike.Spectrum.J_trace, ``Spike.Spectrum.J_coordinate]

-- GraphClustering.Spike.Bounds
private meta def auditBlock101 : Array Name := #[
  ``Spike.Bounds.column_norm, ``Spike.Bounds.secular_sum, ``Spike.Bounds.secular,
  ``Spike.Bounds.margin, ``Spike.Bounds.overlap, ``Spike.Bounds.sign_term,
  ``Spike.Bounds.cross_prob, ``Spike.Bounds.quad_single, ``Spike.Bounds.lin_single,
  ``Spike.Bounds.diag_one, ``Spike.Bounds.entry_one, ``Spike.Bounds.diag_prob,
  ``Spike.Bounds.entry_prob, ``Spike.Bounds.pos, ``Spike.Bounds.ratio, ``Spike.Bounds.edge_nonneg,
  ``Spike.Bounds.edge_add, ``Spike.Bounds.edge_sq, ``Spike.Bounds.vector_large, ``Spike.Bounds.J_le,
  ``Spike.Bounds.trace_lower, ``Spike.Bounds.entry_lower, ``Spike.Bounds.secular_lower]

-- GraphClustering.Spike.Law
private meta def auditBlock102 : Array Name := #[
  ``Spike.Law.sample_measurable, ``Spike.Law.product, ``Spike.Law.prob_transfer]

-- GraphClustering.Spike.Choice
private meta def auditBlock103 : Array Name := #[
  ``Spike.Choice.Llarge, ``Spike.Choice.pos, ``Spike.Choice.ppos, ``Spike.Choice.nonzero,
  ``Spike.Choice.unit_norm, ``Spike.Choice.aspect_bounds, ``Spike.Choice.ratio_eq,
  ``Spike.Choice.shift_size, ``Spike.Choice.signal_gap, ``Spike.Choice.trace_gap,
  ``Spike.Choice.bounds]

-- GraphClustering.TrialCost
private meta def auditBlock104 : Array Name := #[
  ``TrialCost.Test.weaken, ``TrialCost.Test.le, ``TrialCost.Test.lt, ``TrialCost.Test.choose,
  ``TrialCost.Test.and, ``TrialCost.Test.any, ``TrialCost.statistic_run, ``TrialCost.test_blocks,
  ``TrialCost.test_accepts, ``TrialCost.Holds.next, ``TrialCost.compile_run, ``TrialCost.compile,
  ``TrialCost.wire, ``TrialCost.table, ``TrialCost.trial_registers, ``TrialCost.outer_e,
  ``TrialCost.matrix_e, ``TrialCost.attenuation, ``TrialCost.direction, ``TrialCost.gram_apply,
  ``TrialCost.gram_pos, ``TrialCost.update_apply, ``TrialCost.gram_update, ``TrialCost.gram_cols,
  ``TrialCost.Mat.update, ``TrialCost.Mat.weaken, ``TrialCost.Vec.weaken, ``TrialCost.Mat.store,
  ``TrialCost.Vec.store, ``TrialCost.inverse_registers, ``TrialCost.Mat.clip,
  ``TrialCost.History.weaken, ``TrialCost.vec_update, ``TrialCost.History.left,
  ``TrialCost.History.right, ``TrialCost.History.init, ``TrialCost.History.column,
  ``TrialCost.History.row, ``TrialCost.history_step, ``TrialCost.history_run, ``TrialCost.Run.can,
  ``TrialCost.score_value, ``TrialCost.score_run, ``TrialCost.Instr.div_eq,
  ``TrialCost.Instr.root_eq, ``TrialCost.ofRun, ``TrialCost.Can.ofFits, ``TrialCost.Can.sum_fin,
  ``TrialCost.symm_matrixAt, ``TrialCost.normal_registers, ``TrialCost.fourth_trace,
  ``TrialCost.test_tick, ``TrialCost.ordered, ``TrialCost.order_length, ``TrialCost.slot_count,
  ``TrialCost.estimate, ``TrialCost.e_inner, ``TrialCost.expand, ``TrialCost.apply_coord,
  ``TrialCost.adjoint_coord, ``TrialCost.entry_coord, ``TrialCost.trace_coord,
  ``TrialCost.Vec.inner, ``TrialCost.Mat.apply, ``TrialCost.Mat.adj, ``TrialCost.Vec.const,
  ``TrialCost.Vec.smul, ``TrialCost.Vec.sub, ``TrialCost.Vec.norm, ``TrialCost.Vec.branch,
  ``TrialCost.Mat.mul, ``TrialCost.Mat.trace, ``TrialCost.Mat.save, ``TrialCost.Vec.save,
  ``TrialCost.Mat.coordinate, ``TrialCost.Vec.unit, ``TrialCost.Vec.normal, ``TrialCost.cut_coord,
  ``TrialCost.mat_cut]

-- GraphClustering.TrialCost.Run
private meta def auditBlock105 : Array Name := #[
  ``TrialCost.Run.contains, ``TrialCost.Run.inputs, ``TrialCost.Run.const, ``TrialCost.Run.append,
  ``TrialCost.Run.extend]

-- GraphClustering.TrialCost.Can
private meta def auditBlock106 : Array Name := #[
  ``TrialCost.Can.input, ``TrialCost.Can.const, ``TrialCost.Can.mono, ``TrialCost.Can.congr,
  ``TrialCost.Can.weaken, ``TrialCost.Can.pair, ``TrialCost.Can.add, ``TrialCost.Can.sub,
  ``TrialCost.Can.mul, ``TrialCost.Can.div, ``TrialCost.Can.root, ``TrialCost.Can.inv,
  ``TrialCost.Can.branch, ``TrialCost.Can.sum, ``TrialCost.Can.sum_univ, ``TrialCost.Can.collect,
  ``TrialCost.Can.all]

-- GraphClustering.TrialMachine
private meta def auditBlock107 : Array Name := #[
  ``TrialMachine.poly_dot, ``TrialMachine.poly_norm, ``TrialMachine.poly_clip,
  ``TrialMachine.poly_step, ``TrialMachine.poly_accept, ``TrialMachine.poly_count,
  ``TrialMachine.poly_search, ``TrialMachine.polynomial, ``TrialMachine.full,
  ``TrialMachine.random_bound, ``TrialMachine.build]

private meta def auditBlock108 : Array Name := #[
  ``Cycle.Diag.sharp_raw_prod, ``Cycle.Diag.diagram70, ``Cycle.Diag.sharp_path,
  ``Cycle.Diag.sharp_loop, ``Cycle.Diag.sharp_chain_bound, ``Cycle.Diag.sharp_component_bound,
  ``Cycle.Diag.sharp_incidence_prod, ``Cycle.Diag.sharp_power, ``Cycle.Diag.sharp_total,
  ``Cycle.Diag.diagramCost70_nonneg, ``Cycle.Diag.sharpConstant_nonneg, ``Cycle.Diag.sharpEstimate,
  ``Cycle.Diag.sharp_ends, ``Cycle.Diag.sharp_excess_eq, ``Cycle.Diag.sharp_netSum_bound,
  ``Cycle.Diag.sharpCost_eq_prod, ``Cycle.Diag.sharpCost_mono_sq,
  ``Cycle.Diag.Pieces.longLoops_bound, ``Cycle.Diag.sharp_exponent,
  ``Cycle.Diag.sharp_position_nonneg, ``Cycle.Diag.sharp_position_le, ``Cycle.Diag.sharp_noise,
  ``Cycle.Diag.sharp_mean, ``Cycle.Diag.sharp_moved_slot, ``Cycle.Diag.sharp_fixed_slot,
  ``Cycle.Diag.unit_coordinate, ``Cycle.Diag.unit_raw, ``Cycle.Sharp.lemma22_uniform,
  ``Cycle.Sharp.lemma22, ``Likelihood.original_guarantee, ``Likelihood.original_choice,
  ``Likelihood.Original.decay_near, ``Likelihood.Original.decay_far,
  ``Likelihood.Original.decay_both, ``Likelihood.Original.cols_bound,
  ``Likelihood.Original.beta_sq_bound, ``Likelihood.Original.beta_bound,
  ``Likelihood.Original.gain_bound, ``Likelihood.Original.mass_bound,
  ``Pressure.Original.Law.lowerRate_anti, ``Pressure.Original.Law.far_mu,
  ``Pressure.Original.field_parts_split, ``Pressure.Original.postMean_split,
  ``Pressure.Original.postMean_uniform, ``Pressure.Original.field_parts_direct,
  ``Pressure.Original.postMean_direct, ``Pressure.Original.Emp_iff,
  ``Pressure.Original.Emp_measurable, ``Pressure.Original.Emp_tail, ``Pressure.Original.Emp_bound,
  ``Pressure.Original.Emp_high_probability, ``Pressure.Original.thresholdAbs_nn,
  ``Pressure.Original.thresholdSq_nn, ``Pressure.Original.thresholdAbs_meas,
  ``Pressure.Original.window_bound, ``Pressure.Original.thresholdSq_integrable,
  ``Pressure.Original.thresholdSq_mean, ``Pressure.Original.thresholdAbs_sq,
  ``Pressure.Original.U_eq_gap, ``Pressure.Original.gap_bound, ``Pressure.Original.U_bound,
  ``Pressure.Original.threshold_joint, ``Pressure.Original.U_joint,
  ``Pressure.Original.U_measurable, ``Pressure.Original.U_integrable,
  ``Pressure.Original.empSum_pos, ``Pressure.Original.empRisk_pos,
  ``Pressure.Original.empPart_nonneg, ``Pressure.Original.empPart_meas,
  ``Pressure.Original.empPart_integrable_sq, ``Pressure.Original.empPart_second,
  ``Pressure.Original.U_meas_vertex, ``Pressure.Original.U_variance,
  ``Pressure.Original.discrepancy_summable, ``Pressure.Original.Emp_iff_discrepancy,
  ``Pressure.Original.discrepancy_measurable, ``Pressure.Original.discrepancy_second,
  ``Pressure.Original.discrepancy_tail, ``Pressure.Original.field_eq, ``Pressure.Original.abs_load,
  ``Pressure.Original.F_bound, ``Pressure.Original.FTC.per_degree,
  ``Pressure.Original.Emp.discrepancy_sum, ``Pressure.Original.Emp.discrepancy,
  ``Pressure.Original.FTC.population_eq, ``Pressure.Original.Emp.discrepancy_given,
  ``Pressure.Original.FTC.integral_identity, ``Pressure.Original.Emp.good,
  ``Pressure.Original.Emp.good_sqrt, ``Pressure.Original.Emp.logCosh_error,
  ``Pressure.Original.Emp.degree_error, ``Pressure.Original.Emp.square_error,
  ``Pressure.Original.far_prefactor, ``Pressure.Original.farRate_pos,
  ``Pressure.Original.far_exponent, ``Pressure.Original.far_tail, ``Pressure.Original.far_error_sum,
  ``Pressure.Original.far_prefactor_sqrt, ``Pressure.Original.far_error_sum_direct,
  ``Pressure.Original.field_le_P, ``Pressure.Original.field_error_integral,
  ``Pressure.Original.Law.gaussian_integral_of_rate, ``Pressure.Original.Law.gaussian_integral,
  ``Pressure.Original.Law.gaussian_lintegral_of_rate, ``Pressure.Original.Law.gaussian_lintegral,
  ``Pressure.Original.Law.error_integral, ``Pressure.Original.Law.error_lintegral,
  ``Pressure.Original.field_center, ``Pressure.Original.field_integrable,
  ``Pressure.Original.field_domination, ``Pressure.Original.field_pair_integral,
  ``Pressure.Original.field_integral, ``Pressure.Original.field_lintegral,
  ``Pressure.Original.lowerRate_uniform, ``Pressure.Original.lossScale_nonneg,
  ``Pressure.Original.lossScale_eventually, ``Pressure.Original.lossScale_bound,
  ``Pressure.Original.field_absorb, ``Pressure.Original.field_error_lintegral,
  ``Pressure.Original.Emp.size_error, ``Pressure.Original.Emp.integrated_le_F,
  ``Pressure.Original.log_penalty_bounds, ``Pressure.Original.fieldCost_nonneg,
  ``Pressure.Original.integrated_le_F, ``Pressure.Original.integrate_error,
  ``Pressure.Original.cosh_poly, ``Pressure.Original.original_load,
  ``Pressure.Original.logCosh_site, ``Pressure.Original.logCosh_deriv_bound,
  ``Pressure.Original.logCosh_zero_bound, ``Pressure.Original.cosh_integral_one,
  ``Pressure.Original.logCosh_slope, ``Pressure.Original.logCosh_hasDerivAt,
  ``Pressure.Original.logCosh_continuous_deriv, ``Pressure.Original.Moments.positive,
  ``Pressure.Original.Moments.stationary_bound, ``Pressure.Original.Law.maximizer,
  ``Pressure.Original.Law.maximizer_unique, ``Pressure.Original.Law.max_decrease,
  ``Pressure.Original.Law.max_zero, ``Pressure.Original.Law.max_square,
  ``Pressure.Original.degree_increment, ``Pressure.Original.u_lt, ``Pressure.Original.tilt_poly,
  ``Pressure.Original.tilt_energy, ``Pressure.Original.Law.tilt_summable,
  ``Pressure.Original.Law.energy_hasSum, ``Pressure.Original.Law.pressure_increment,
  ``Pressure.Original.Law.quadratic, ``Pressure.Original.derivative_penalty,
  ``Pressure.Original.Law.deriv_tilt, ``Pressure.Original.Law.max_deriv,
  ``Pressure.Original.Law.max_deriv_jensen, ``Pressure.Original.Law.max_continuous,
  ``Pressure.Original.Law.max_decrease_jensen, ``Pressure.Original.Law.max_square_jensen,
  ``Pressure.Original.G_bound, ``Pressure.Original.G_mono, ``Pressure.Original.G_tangent,
  ``Pressure.Original.G_comp, ``Pressure.Original.G_step, ``Pressure.Original.G_term,
  ``Pressure.Original.Law.G_sum, ``Pressure.Original.Moments.nonneg,
  ``Pressure.Original.Law.G_jensen, ``Pressure.Original.Law.G_decrease,
  ``PairCount.Original.G_deriv2, ``PairCount.Original.curvature,
  ``PairCount.Original.quadratic_loss, ``PairCount.Original.mesh,
  ``PairCount.Original.radius_eventually, ``PairCount.Original.log_factor,
  ``PairCount.Original.penalty_tanh, ``PairCount.Original.value_tanh,
  ``PairCount.Original.tanh_deriv, ``PairCount.Original.tanh_lipschitz,
  ``PairCount.Original.abs_tanh_le, ``PairCount.Original.continuous_G, ``PairCount.Original.G_deriv,
  ``PairCount.Original.center_stationary]

private meta def auditBlock109 : Array Name := #[
  ``PairCount.Original.center_le_overlap, ``PairCount.Original.center_small,
  ``PairCount.Original.tanh_pos, ``PairCount.Original.center_unique,
  ``PairCount.Original.center_large, ``PairCount.Original.overlapAt_le,
  ``PairCount.Original.overlapAt_exists, ``PairCount.Original.centerZ_spec,
  ``PairCount.Original.farCenters_card, ``PairCount.Original.farCenters_bounds,
  ``PairCount.Original.mem_farCenters, ``PairCount.Original.far_sum,
  ``PairCount.Original.localCost_pos, ``PairCount.Original.farCost_pos,
  ``PairCount.Original.pairing_local, ``PairCount.Original.pairing_far,
  ``PairCount.Original.pairing_bound, ``Pressure.Original.Law.summand_nonneg,
  ``Pressure.Original.Law.summand_le, ``Pressure.Original.Law.score_sum,
  ``Pressure.Original.Law.score_nonneg, ``Pressure.Original.Law.score_le,
  ``Pressure.Original.Law.score_continuous, ``Pressure.Original.Law.root_exists,
  ``Pressure.Original.Law.mu_spec, ``Pressure.Original.Law.mu_nonneg, ``Pressure.Original.Law.mu_le,
  ``Pressure.Original.Law.score_anti, ``Pressure.Original.Law.root_order,
  ``Pressure.Original.Law.root_unique, ``Pressure.Original.Law.mu_zero,
  ``Pressure.Original.Law.stationary, ``Pressure.Original.Law.mu_pos,
  ``Pressure.Original.Law.strict_upper, ``Pressure.Original.Law.strict_scaled,
  ``Pressure.Original.tanh_pos, ``Pressure.Original.tanh_nonneg, ``Pressure.Original.sinh_deriv,
  ``Pressure.Original.cosh_deriv, ``Pressure.Original.tanh_deriv, ``Pressure.Original.tanh_add,
  ``Pressure.Original.tanh_mul_le, ``Pressure.Original.deriv_response,
  ``Pressure.Original.Law.response_nonneg, ``Pressure.Original.Law.response_le,
  ``Pressure.Original.Law.denom_pos, ``Pressure.Original.Law.lowerRate_pos,
  ``Pressure.Original.response_continuous, ``Pressure.Original.rate_diag,
  ``Pressure.Original.Law.bridge_continuous, ``Pressure.Original.Law.speed_continuous,
  ``Pressure.Original.Law.bend_continuous, ``Pressure.Original.Law.rate_continuous,
  ``Pressure.Original.Law.mu_deriv, ``Pressure.Original.Law.mu_derivAt,
  ``Pressure.Original.Law.muSlope_lower, ``Pressure.Original.Law.muSlope_pos,
  ``Pressure.Original.Law.mu_lower, ``Pressure.Original.Law.mu_upper,
  ``Pressure.Original.divided_identity, ``Pressure.Original.secant_same,
  ``Pressure.Original.secant_point, ``Pressure.Original.secant_cont, ``Pressure.Original.cosh_sq_le,
  ``Pressure.Original.Law.secant_bounds, ``Pressure.Original.Law.one_secant,
  ``Pressure.Original.Law.bridge_one, ``Pressure.Original.Law.bridge_pos,
  ``Pressure.Original.Law.bridge_le, ``Pressure.Original.Law.speed_nonneg,
  ``Pressure.Original.Law.bend_nonneg, ``Pressure.Original.Law.speed_le,
  ``Pressure.Original.Law.bend_le, ``Pressure.Original.Law.speed_sum,
  ``Pressure.Original.Law.bend_sum, ``Pressure.Original.Law.rate_denom,
  ``Pressure.Original.Law.increment, ``Pressure.Original.Law.rate_nonneg,
  ``Pressure.Original.Law.rate_le, ``Pressure.Original.Law.rate_lower,
  ``Pressure.Original.Law.slope_lower, ``Pressure.Original.Law.mu_continuous,
  ``Pressure.Original.coefficientMin_pos, ``Pressure.Original.coefficientMax_pos,
  ``Pressure.Original.uniformRate_pos, ``Pressure.Original.loading_cap,
  ``Pressure.Original.coefficient_bounds, ``Pressure.Original.coefficient_pos,
  ``Pressure.Original.degree_one, ``Pressure.Original.population_law,
  ``Pressure.Original.population_moments, ``Pressure.Original.population_rate,
  ``Pressure.Original.population_square, ``Pressure.Original.population_derivative,
  ``Pressure.Original.population_upper, ``PairCount.Original.undo_eq, ``PairCount.Original.ratio,
  ``PairCount.Original.uniform_ratio, ``PairCount.Original.atom_bound,
  ``PairCount.Original.histogram_at, ``PairCount.Original.histogram,
  ``PairCount.Original.information_eq, ``PairCount.Original.uniform_atom,
  ``PairCount.Original.denominator, ``PairCount.Original.core_lower, ``PairCount.Original.numerator,
  ``PairCount.Original.numerator_global, ``PairCount.Original.overlap_strict,
  ``PairCount.Original.center_parameter, ``PairCount.Original.overlap_onto,
  ``PairCount.Original.histogram_from_atoms, ``PairCount.Original.outer_atomCost,
  ``PairCount.Original.outer_sublinear, ``PairCount.Original.core_eventually,
  ``PairCount.Original.outer_uniform, ``PairCount.Original.entropy_bound,
  ``PairCount.Original.word_mass_pos, ``PairCount.Original.word_mass_bound,
  ``PairCount.Original.biased_sum, ``PairCount.Original.biased_spin,
  ``PairCount.Original.biased_left, ``PairCount.Original.biased_right,
  ``PairCount.Original.diff_formula, ``PairCount.Original.diff_bound,
  ``PairCount.Original.group_mass, ``PairCount.Original.biased_lower,
  ``PairCount.Original.biased_normalizer, ``PairCount.Original.bias_factor,
  ``PairCount.Original.law_eq, ``PairCount.Original.law_pairs, ``PairCount.Original.correction_zero,
  ``PairCount.Original.correction_pos, ``PairCount.Original.correction_bounds,
  ``PairCount.Original.correction_term, ``PairCount.Original.mode_eq,
  ``PairCount.Original.mode_lower, ``PairCount.Original.mode_upper,
  ``Pressure.Original.integrated_point, ``Pressure.Original.postMean_le_field,
  ``Pressure.Original.postMean_fieldWeight, ``Pressure.Original.postMean_fields,
  ``Pressure.Original.fields_domination, ``Pressure.Original.retained_uniform]

private meta def auditBlock110 : Array Name := #[
  ``Likelihood.Original.lemma25_recovery, ``Likelihood.Original.lemma25,
  ``Likelihood.Original.fixed_angle, ``Likelihood.Original.density25,
  ``Likelihood.Original.pair_bounds, ``Likelihood.Original.split_angle,
  ``Likelihood.Original.enlarge, ``Likelihood.Original.uniform]

private meta def auditBlock111 : Array Name := #[
  ``Likelihood.Paper.lemma25_recovery, ``Likelihood.Paper.lemma25, ``Likelihood.Paper.transfer,
  ``Likelihood.Paper.density25, ``Likelihood.Paper.pair_bounds, ``Likelihood.Paper.fields,
  ``Likelihood.Paper.estimates, ``Likelihood.Paper.angular, ``Likelihood.Paper.near_of_tendsto,
  ``Likelihood.Paper.uniform, ``Pressure.Paper.field_parts_split, ``Pressure.Paper.postMean_split,
  ``PairCount.Original.binCost_bounds, ``PairCount.Original.spinSize_lower,
  ``PairCount.Original.spin_loss, ``PairCount.Original.paper_denominator,
  ``PairCount.Original.fair_formula, ``PairCount.Original.fair_pos,
  ``PairCount.Original.fair_stirling, ``PairCount.Original.spinSize_total,
  ``PairCount.Original.spinSize_exact, ``PairCount.Original.spinSize_departure,
  ``PairCount.Original.spinSize_departure_hist, ``PairCount.Original.spinSize_departure_le,
  ``PairCount.Original.fair_factorization, ``PairCount.Original.spin_information,
  ``PairCount.Original.binomial_mode, ``Pressure.Paper.rate_pos, ``Pressure.Paper.far_prefactor,
  ``Pressure.Paper.far_tail, ``Pressure.Paper.far_error_sum, ``PairCount.Paper.pairing_bound,
  ``PairCount.Paper.localCost_pos, ``PairCount.Paper.farCost_pos,
  ``PairCount.Paper.mixture_expansion, ``PairCount.Paper.mixture_bound,
  ``PairCount.Paper.histogram_at, ``PairCount.Paper.histogram, ``PairCount.Paper.numeratorCost_pos,
  ``PairCount.Paper.coreCost_pos, ``PairCount.Paper.histCost_pos, ``PairCount.Paper.numerator,
  ``PairCount.Paper.mixtureProb_pos, ``PairCount.Paper.mixtureProb_lt, ``PairCount.Paper.tilt_small,
  ``PairCount.Paper.law_total, ``PairCount.Paper.law_nonneg, ``PairCount.Paper.numerator_global,
  ``PairCount.Paper.law_lower, ``PairCount.Paper.spin_paint, ``PairCount.Paper.productMass_eq,
  ``PairCount.Paper.sum_paint, ``PairCount.Paper.product_test, ``PairCount.Paper.weighted_products,
  ``PairCount.Paper.tilted_total, ``Pressure.Paper.postMean_le_field, ``PairCount.Paper.binCost_pos,
  ``PairCount.Paper.bin_lower_tail, ``PairCount.Paper.exp_le_bin, ``PairCount.Paper.bin_le,
  ``PairCount.Paper.uniformCost_pos, ``PairCount.Paper.uniform_atom_le]

private meta def auditBlock112 : Array Name := #[
  ``UniformBits.width_eq, ``UniformBits.width_le, ``UniformBits.read_lt, ``UniformBits.read_digits,
  ``UniformBits.digits_read, ``UniformBits.readWord_eq, ``UniformBits.writeWord_eq,
  ``UniformBits.join_lt, ``UniformBits.split_join, ``UniformBits.join_split,
  ``UniformBits.index_val, ``UniformBits.wordCode_val, ``UniformBits.lit_eval,
  ``UniformBits.lit_ops, ``UniformBits.lit_safe, ``UniformBits.scan_safe, ``UniformBits.scan_ops,
  ``UniformBits.scan_eval, ``UniformBits.decodeExpr_cost, ``UniformBits.decodeExpr_safe,
  ``UniformBits.decodeExpr_wordCode, ``UniformBits.decodeExpr_index, ``UniformBits.decodeExpr_read,
  ``UniformBits.rejectExpr_eval, ``UniformBits.drawExpr_eval, ``UniformBits.drawExpr_safe,
  ``UniformBits.drawExpr_cost, ``UniformBits.drawCost_mono, ``UniformBits.colorCost_bound,
  ``UniformBits.read_eq_rank, ``UniformBits.index_eq, ``UniformBits.readExpr_safe,
  ``UniformBits.readExpr_cost, ``UniformBits.readExpr_eval, ``UniformBits.endpointExpr_cost,
  ``UniformBits.midpointExpr_cost, ``UniformBits.endpointExpr_safe, ``UniformBits.midpointExpr_safe,
  ``UniformBits.readWordExpr_eval, ``UniformBits.endpointExpr_eval, ``UniformBits.midpointExpr_eval,
  ``UniformBits.bitTest_eval, ``UniformBits.wordTest_eval, ``UniformBits.wordTest_safe,
  ``UniformBits.wordTest_cost, ``UniformBits.accepted_eval, ``UniformBits.accepted_cost,
  ``UniformBits.totalExpr_eval, ``UniformBits.totalExpr_cost, ``UniformBits.totalExpr_safe,
  ``UniformBits.firstColor_eq, ``UniformBits.draw_eq, ``UniformBits.bitDraws_eq,
  ``UniformBits.color_replace, ``UniformBits.bitDraws_tv, ``UniformBits.postWord_preserving,
  ``UniformBits.postBits_preserving, ``UniformBits.point_eq, ``UniformBits.complete_eq,
  ``UniformBits.post_replace, ``UniformBits.transfer, ``Uniform.Cert.mono, ``Uniform.Cert.congr,
  ``Uniform.Cert.var, ``Uniform.Cert.one, ``Uniform.Cert.nat, ``Uniform.Cert.weight,
  ``Uniform.Cert.add, ``Uniform.Cert.sub, ``Uniform.Cert.mul, ``Uniform.Cert.div,
  ``Uniform.Cert.sum, ``Cycle.Compute.FeatureProgram.eval_first,
  ``Cycle.Compute.FeatureProgram.eval_shift, ``Cycle.Compute.FeatureProgram.eval_fromTemp,
  ``Cycle.Compute.FeatureProgram.eval_next, ``Cycle.Compute.FeatureProgram.tables_eq,
  ``Cycle.Compute.FeatureProgram.safe_first, ``Cycle.Compute.FeatureProgram.safe_shift,
  ``Cycle.Compute.FeatureProgram.safe_fromTemp, ``Cycle.Compute.FeatureProgram.safe_next,
  ``Cycle.Compute.readRow_advance, ``Cycle.Compute.readRow_sq, ``Cycle.Compute.readRow_next,
  ``Cycle.Compute.featureRows_eq, ``Cycle.Compute.featureWeights_eq, ``Cycle.Compute.W_den_table,
  ``Cycle.Compute.FeatureProgram.destinations_nodup,
  ``Cycle.Compute.FeatureProgram.destinations_mem, ``Cycle.Compute.FeatureProgram.destinations_card,
  ``Cycle.Compute.FeatureProgram.generate_safe, ``Cycle.Compute.FeatureProgram.generate_eval,
  ``Cycle.Compute.FeatureProgram.generate_weights, ``Cycle.Compute.FeatureProgram.generate_ridge,
  ``Cycle.Compute.FeatureProgram.W_den_program, ``Cycle.Compute.FeatureProgram.cost_first,
  ``Cycle.Compute.FeatureProgram.cost_shift, ``Cycle.Compute.FeatureProgram.cost_fromTemp,
  ``Cycle.Compute.FeatureProgram.cost_next, ``Cycle.Compute.FeatureProgram.rowCost_bound,
  ``Cycle.Compute.FeatureProgram.cost_stages, ``Cycle.Compute.FeatureProgram.generate_cost,
  ``Cycle.Compute.FeatureProgram.live_le, ``Cycle.Compute.FeatureProgram.generate_bound,
  ``UniformDyadic.weight_eval, ``UniformDyadic.mass_eval, ``UniformDyadic.posterior_eval,
  ``UniformDyadic.weight_safe, ``UniformDyadic.mass_safe, ``UniformDyadic.posterior_safe,
  ``UniformDyadic.weight_ops, ``UniformDyadic.mass_ops, ``UniformDyadic.posterior_ops,
  ``UniformDyadic.posteriorCost_le, ``UniformDyadic.posterior_cubic, ``UniformDyadic.row_eval,
  ``UniformDyadic.select_eval, ``UniformDyadic.posteriorAt_eval, ``UniformDyadic.select_safe,
  ``UniformDyadic.posteriorAt_safe, ``UniformDyadic.posteriorCost_mono, ``UniformDyadic.row_ops,
  ``UniformDyadic.select_ops, ``UniformDyadic.posteriorAt_ops, ``UniformDyadic.fit_posterior,
  ``UniformDyadic.natExpr_eval, ``UniformDyadic.natExpr_safe, ``UniformDyadic.natExpr_ops,
  ``UniformDyadic.power_eval, ``UniformDyadic.power_safe, ``UniformDyadic.power_ops,
  ``UniformDyadic.roots_eval, ``UniformDyadic.roots_safe, ``UniformDyadic.roots_ops,
  ``UniformDyadic.fac_eval, ``UniformDyadic.fac_safe, ``UniformDyadic.fac_ops,
  ``UniformDyadic.sumExpr_eval, ``UniformDyadic.sumExpr_safe, ``UniformDyadic.sumExpr_ops,
  ``UniformDyadic.posteriorAtCost_poly, ``UniformDyadic.fittedCost_poly,
  ``UniformDyadic.graphCost_poly, ``UniformDyadic.graphPosterior_poly,
  ``UniformDyadic.fittedSlot_eval, ``UniformDyadic.fittedSlot_safe, ``UniformDyadic.fittedSlot_ops,
  ``UniformDyadic.fitted_ops, ``UniformDyadic.fitted_spec, ``UniformDyadic.degreeExpr_eval,
  ``UniformDyadic.equalExpr_eval, ``UniformDyadic.freqExpr_eval, ``UniformDyadic.graphSlot_eval,
  ``UniformDyadic.degreeExpr_safe, ``UniformDyadic.freqExpr_safe, ``UniformDyadic.graphSlot_safe,
  ``UniformDyadic.degreeExpr_ops, ``UniformDyadic.equalExpr_ops, ``UniformDyadic.freqExpr_ops,
  ``UniformDyadic.graphSlot_ops, ``UniformDyadic.graphPosterior_ops,
  ``UniformDyadic.graph_posterior, ``UniformDyadic.gridExp_eval, ``UniformDyadic.search_eval,
  ``UniformDyadic.rateExp_eval, ``UniformDyadic.search_safe, ``UniformDyadic.rateExp_safe,
  ``UniformDyadic.denom_le, ``UniformDyadic.search_ops, ``UniformDyadic.rateExp_ops,
  ``Uniform.Interpolation.value_eq, ``Uniform.Expr.execute_eq, ``Uniform.Expr.charge_le,
  ``Uniform.Uses.imp, ``UniformExp.eval_sumExpr, ``UniformExp.field_sumExpr,
  ``UniformExp.safe_sumExpr, ``UniformExp.ops_sumExpr, ``UniformExp.eval_weightExpr,
  ``UniformExp.field_weightExpr]

private meta def auditBlock113 : Array Name := #[
  ``UniformExp.safe_weightExpr, ``UniformExp.ops_weightExpr, ``UniformExp.eval_massExpr,
  ``UniformExp.field_massExpr, ``UniformExp.safe_massExpr, ``UniformExp.ops_massExpr,
  ``UniformExp.eval_posteriorExpr, ``UniformExp.field_posteriorExpr,
  ``UniformExp.safe_posteriorExpr, ``UniformExp.ops_posteriorExpr_row,
  ``UniformExp.ops_posteriorExpr, ``UniformExp.posteriorExpr_error, ``UniformExp.eval_natExpr,
  ``UniformExp.field_natExpr, ``UniformExp.safe_natExpr, ``UniformExp.ops_natExpr,
  ``UniformExp.eval_powExpr, ``UniformExp.field_powExpr, ``UniformExp.safe_powExpr,
  ``UniformExp.ops_powExpr, ``UniformExp.eval_factExpr, ``UniformExp.field_factExpr,
  ``UniformExp.safe_factExpr, ``UniformExp.ops_factExpr, ``UniformExp.eval_expExpr,
  ``UniformExp.field_expExpr, ``UniformExp.safe_expExpr, ``UniformExp.ops_expExpr,
  ``UniformExp.eval_phiExpr, ``UniformExp.field_phiExpr, ``UniformExp.safe_phiExpr,
  ``UniformExp.ops_phiExpr, ``UniformExp.expExpr_error, ``Uniform.Expr.eval_sumList,
  ``Uniform.Expr.safe_sumList, ``Uniform.Expr.cost_sumList, ``Uniform.Expr.eval_sum,
  ``Uniform.Expr.safe_sum, ``Uniform.Expr.cost_sum, ``Uniform.Expr.eval_prodList,
  ``Uniform.Expr.safe_prodList, ``Uniform.Expr.cost_prodList, ``Uniform.Expr.eval_prod,
  ``Uniform.Expr.safe_prod, ``Uniform.Expr.cost_prod, ``Uniform.factorial_spec,
  ``Uniform.factorial_cert, ``UniformFit.mesh_pos, ``UniformFit.le_mesh,
  ``UniformFit.mesh_lt_two_mul, ``UniformFit.mesh_le_two_mul, ``UniformFit.depth_le,
  ``UniformFit.scaled_pow, ``UniformFit.fit_work_bound, ``UniformFit.index_card,
  ``UniformFit.index_bound, ``UniformFit.fit_spec, ``UniformFit.fit_rates, ``UniformFit.fit_grid,
  ``UniformFit.fit_accuracy, ``UniformFit.fit_tail, ``UniformFit.fit_estimation,
  ``UniformGrid.evalRat_cast, ``UniformGrid.scaleRat_pos, ``UniformGrid.scaleRat_cast,
  ``UniformGrid.runRat_cast, ``UniformGrid.histogramRat_cast, ``UniformGrid.fitRat_cast,
  ``UniformGrid.graphFit_cast, ``UniformGrid.dyadicGraphFit_cast, ``UniformGrid.codes_length,
  ``UniformGrid.codes_nodup, ``UniformGrid.codes_enum, ``UniformGrid.phi_cost,
  ``UniformGrid.entry_cost, ``UniformGrid.program_basic, ``UniformGrid.program_safe,
  ``UniformGrid.program_eval, ``UniformGrid.program_work, ``UniformGrid.program_poly,
  ``UniformGrid.program_fit, ``UniformGrid.dyadic_fit, ``Uniform.Score.generated_work,
  ``Uniform.Score.lemma31, ``Cycle.Compute.eval_pairCovExpr, ``Cycle.Compute.safe_pairCovExpr,
  ``Cycle.Compute.cost_pairCovExpr, ``Cycle.Compute.eval_pairQExpr, ``Cycle.Compute.safe_pairQExpr,
  ``Cycle.Compute.cost_pairQExpr, ``Cycle.Compute.eval_pairExpr, ``Cycle.Compute.safe_pairExpr,
  ``Cycle.Compute.cost_pairExpr, ``Cycle.Compute.eval_entryProduct,
  ``Cycle.Compute.safe_entryProduct, ``Cycle.Compute.cost_entryProduct,
  ``Cycle.Compute.eval_diagExpr, ``Cycle.Compute.safe_diagExpr, ``Cycle.Compute.cost_diagExpr,
  ``Cycle.Compute.eval_shiftNode, ``Cycle.Compute.safe_shiftNode, ``Cycle.Compute.cost_shiftNode,
  ``Cycle.Compute.eval_shiftedExpr, ``Cycle.Compute.safe_shiftedExpr,
  ``Cycle.Compute.cost_shiftedExpr, ``Uniform.cert_multi, ``Uniform.Ordered.nodup,
  ``Uniform.Ordered.mem, ``Uniform.Ordered.length, ``Uniform.Ordered.complete,
  ``Uniform.Score.order_cert, ``Uniform.crossScalar_cert, ``Uniform.traceScalar_cert,
  ``Uniform.crossExpr_cert, ``Uniform.outer_cert, ``UniformPosterior.encode_preserving,
  ``UniformPosterior.measurable_complete, ``UniformPosterior.disagreement,
  ``UniformPosterior.transfer, ``UniformPosterior.rank_lt, ``UniformPosterior.rank_injective,
  ``UniformPosterior.cell_preserving, ``UniformPosterior.point_mem, ``UniformPosterior.cell_close,
  ``UniformPosterior.sample_error, ``UniformPosterior.eventually_large,
  ``UniformPosterior.Large.pos, ``UniformPosterior.Large.sq, ``UniformPosterior.Large.err_le,
  ``UniformPosterior.Large.half_cell, ``UniformPosterior.weights_ok,
  ``UniformPosterior.chooseLabel_eq, ``UniformPosterior.draw_eq, ``Cycle.Compute.basisValue_eval,
  ``Cycle.Compute.bump_eval, ``Cycle.Compute.advance_eval, ``Cycle.Compute.eval_nodeSum,
  ``Cycle.Compute.safe_nodeSum, ``Cycle.Compute.cost_nodeSum, ``Cycle.Compute.eval_gridBasisExpr,
  ``Cycle.Compute.eval_advanceExpr, ``Cycle.Compute.safe_advanceExpr,
  ``Cycle.Compute.cost_advanceExpr, ``Uniform.Score.den_cert, ``Uniform.Score.num_cert,
  ``Uniform.Score.run_safe, ``Uniform.Score.run_eq, ``Uniform.Score.work_le,
  ``Uniform.Score.numRun_eq, ``Uniform.Score.denRun_eq, ``Uniform.Score.num_safe,
  ``Uniform.Score.den_safe, ``Uniform.Score.num_work, ``Uniform.Score.den_work,
  ``Uniform.Score.cost_offsetVar, ``Uniform.Score.matrix_safe, ``Uniform.Score.matrix_work,
  ``Uniform.Trace.productWork_le, ``Uniform.Trace.work_le, ``Uniform.Trace.bound_le,
  ``Uniform.Trace.safe_matrixExpr, ``Uniform.Trace.safe_diagExpr, ``Uniform.Trace.safe_multiplier,
  ``Uniform.Trace.safe_scalarExpr, ``Uniform.Trace.cost_matrixExpr, ``Uniform.Trace.cost_diagExpr,
  ``Uniform.Trace.cost_scalarExpr, ``Uniform.Trace.product_eq, ``Uniform.Trace.eval_multiplier,
  ``Uniform.Trace.eval_diagExpr, ``Uniform.Trace.eval_scalarExpr, ``Uniform.Trace.tables_eq,
  ``Uniform.Trace.run_eq, ``Uniform.Trace.run_numerator, ``Uniform.Trace.run_mg,
  ``Uniform.Interpolation.basis_degree, ``Uniform.Interpolation.basis_value,
  ``Uniform.Interpolation.coefficient, ``Uniform.Interpolation.safe,
  ``Uniform.Interpolation.instruction_cost]

private meta def auditBlock114 : Array Name := #[
  ``Uniform.Interpolation.instruction_eval, ``Uniform.Interpolation.generate_correct,
  ``Uniform.Interpolation.generate_safe, ``Uniform.Interpolation.generate_cost]

private meta def auditBlock115 : Array Name := #[
  ``UniformFit.fit_certificate, ``UniformFit.fit_joint, ``UniformDyadic.pathDegreeExpr_eval,
  ``UniformDyadic.pathSlot_eval, ``UniformDyadic.pathSlot_safe, ``UniformDyadic.pathDegreeExpr_ops,
  ``UniformDyadic.pathSlot_ops, ``UniformDyadic.pathPosterior_ops, ``UniformDyadic.path_posterior,
  ``UniformDyadic.pathPosterior_poly, ``UniformDyadic.meanExpr_eval, ``UniformDyadic.auxExpr_eval,
  ``UniformDyadic.auxExpr_safe, ``UniformDyadic.auxExpr_ops, ``UniformDyadic.selectExpr_ops,
  ``UniformDyadic.selectExpr_safe, ``UniformDyadic.selectExpr_eval]

private meta def auditBlock116 : Array Name := #[
  ``UniformDyadic.seed_point, ``UniformDyadic.point_range, ``UniformDyadic.pass_correct,
  ``UniformDyadic.pass_bound, ``UniformDyadic.pass_poly]

private meta def auditBlock117 : Array Name := #[
  ``Uniform.indices_mesh, ``Uniform.trials_order, ``Uniform.indices_complete,
  ``Uniform.trials_count, ``CandidateNet.Work.select_ordered,
  ``CandidateNet.Work.Implements.canonical_sweep]

private meta def auditBlock118 : Array Name := #[
  ``Uniform.Horizon.ceil_eq_clog, ``Uniform.Horizon.timeExpr_eval,
  ``Uniform.Horizon.timeExpr_nonneg, ``Uniform.Horizon.threshold_eval,
  ``Uniform.Horizon.threshold_le, ``Uniform.Horizon.scan_eval, ``Uniform.Horizon.program_eval,
  ``Uniform.Horizon.scan_index, ``Uniform.Horizon.run_eq, ``Uniform.Horizon.program_safe,
  ``Uniform.Horizon.scan_ops, ``Uniform.Horizon.program_count, ``Uniform.Horizon.program_ops,
  ``UniformTrialCandidate.digit_eval, ``UniformTrialCandidate.digit_safe,
  ``UniformTrialCandidate.digit_ops, ``UniformTrialCandidate.guarded_eval,
  ``UniformTrialCandidate.guarded_safe, ``UniformTrialCandidate.guarded_ops,
  ``UniformTrialCandidate.massExpr_eval, ``UniformTrialCandidate.massExpr_nonneg,
  ``UniformTrialCandidate.massExpr_safe, ``UniformTrialCandidate.massExpr_ops,
  ``UniformTrialCandidate.expr_eval, ``UniformTrialCandidate.expr_safe,
  ``UniformTrialCandidate.expr_ops, ``UniformTrialCandidate.cost_le, ``UniformTrial.prepared,
  ``UniformTrial.prepared_safe, ``UniformTrial.prepare_cost, ``UniformTrial.polynomial,
  ``UniformTrial.trial, ``UniformTrial.scan_bound, ``UniformTrial.flag_iff, ``UniformTrial.scan_eq,
  ``UniformTrial.avg_eq, ``UniformTrial.abs_eq, ``UniformTrial.clip_eq, ``UniformTrial.report_eq,
  ``UniformTrial.test_iff, ``UniformTrial.keep_iff, ``UniformTrial.safe]

private meta def auditBlock119 : Array Name := #[
  ``UniformAttenuation.base_eval, ``UniformAttenuation.base_safe, ``UniformAttenuation.sigma_eval,
  ``UniformAttenuation.sigma_safe, ``UniformAttenuation.generate_safe, ``UniformAttenuation.run_eq,
  ``UniformAttenuation.work_poly, ``UniformAttenuation.work_le, ``UniformCandidate.visit_eq,
  ``UniformCandidate.loop_eq, ``UniformCandidate.loop_safe, ``UniformCandidate.correct,
  ``UniformCandidate.polynomial, ``UniformCandidate.row_cost, ``UniformCandidate.filter_cost,
  ``UniformCandidate.visit_cost, ``UniformCandidate.loop_cost, ``UniformCandidate.work_le,
  ``UniformCandidate.Energy.avgRate_eval, ``UniformCandidate.Energy.ratio_eval,
  ``UniformCandidate.Energy.sizeMass_eval, ``UniformCandidate.Energy.average_eval,
  ``UniformCandidate.Energy.generate_eval, ``UniformCandidate.Energy.avgRate_safe,
  ``UniformCandidate.Energy.ratio_safe, ``UniformCandidate.Energy.sizeMass_safe,
  ``UniformCandidate.Energy.moment_safe, ``UniformCandidate.Energy.generate_safe,
  ``UniformCandidate.Energy.avgRate_ops, ``UniformCandidate.Energy.ratio_ops,
  ``UniformCandidate.Energy.sizeMass_ops, ``UniformCandidate.Energy.average_ops,
  ``UniformCandidate.Energy.moment_ops, ``UniformCandidate.Energy.generate_ops,
  ``UniformCandidate.read_packet, ``UniformCandidate.read_slot, ``UniformCandidate.read_moment,
  ``UniformCandidate.moment_safe, ``UniformCandidate.registers_eq, ``UniformCandidate.passes_iff,
  ``UniformCandidate.guard_iff, ``UniformCandidate.last_iff, ``UniformCandidate.check_safe,
  ``UniformCandidate.check_eq, ``UniformCandidate.far_safe, ``UniformCandidate.far_test,
  ``UniformCandidate.separates, ``UniformCandidate.Program.loop_size,
  ``UniformCandidate.Program.run_size, ``UniformCandidate.rows_size,
  ``UniformCandidate.canonical_spec, ``UniformCandidate.canonical_length,
  ``UniformCandidate.canonical_at, ``UniformCandidate.rows_length, ``UniformCandidate.rows_spec,
  ``UniformCandidate.mem_rows, ``UniformClip.fromInput_ok, ``UniformClip.fromStore_ok,
  ``UniformClip.column_ok, ``UniformClip.step_ok, ``UniformClip.finish_ok, ``UniformClip.implements,
  ``UniformClip.correct, ``UniformClip.safe, ``UniformClip.eval_eq, ``UniformClip.work_bound_exact,
  ``UniformClip.work_le_six, ``UniformClip.entries_operator, ``UniformClip.safe_data,
  ``UniformClip.eval_matrix, ``UniformClip.charge_bound, ``UniformClip.work_bound,
  ``UniformClip.Schedule.assemble_bound, ``UniformClip.Schedule.Correct.steps,
  ``UniformClip.Schedule.Correct.result, ``UniformClip.Schedule.Correct.eval_eq,
  ``UniformColors.seed_eq, ``UniformColors.seed_card, ``UniformColors.draw_eq,
  ``UniformColors.generate_eval, ``UniformColors.generate_safe, ``UniformColors.work_le,
  ``UniformColors.trial_le, ``UniformColors.estimate_le, ``UniformColors.color_le,
  ``UniformColors.work_poly, ``UniformColors.Cutoff.test_eval, ``UniformColors.Cutoff.scan_index,
  ``UniformColors.Cutoff.program_run, ``UniformColors.Cutoff.index_cutoff,
  ``UniformColors.Cutoff.run_eq_of_le, ``UniformColors.Cutoff.run_eq,
  ``UniformColors.Cutoff.eventually_eq, ``UniformColors.Cutoff.program_eval,
  ``UniformColors.Cutoff.scan_safe, ``UniformColors.Cutoff.program_safe,
  ``UniformColors.Cutoff.scan_ops, ``UniformColors.Cutoff.program_ops,
  ``UniformColors.repetitions_eval, ``UniformColors.repetitions_safe,
  ``UniformColors.repetitions_ops, ``UniformColors.setup_bound, ``UniformColors.setup,
  ``UniformColors.work_direct, ``UniformColors.all_orders, ``UniformDecision.budget_poly,
  ``UniformDecision.work_le, ``UniformDecision.entries_operator, ``UniformDecision.attenuation_eq,
  ``UniformDecision.safe, ``UniformDecision.run_eq, ``Cycle.Compute.FeatureProgram.executeMiddle_eq,
  ``Cycle.Compute.FeatureProgram.Plan.execute_eq, ``Cycle.Compute.FeatureProgram.rowCharge_le,
  ``Cycle.Compute.FeatureProgram.Plan.charge_le, ``UniformFive.draws_eq, ``UniformFive.count_poly,
  ``UniformFive.polynomial, ``UniformFive.work_le, ``UniformFive.correct, ``UniformFive.code_eq,
  ``UniformFive.full, ``UniformFour.polynomial, ``UniformFour.code_eq, ``UniformFour.correct,
  ``UniformFour.full, ``UniformFourth.sqEntry_eval, ``UniformFourth.trace_eval,
  ``UniformFourth.run_eq, ``UniformFourth.generate_safe, ``UniformFourth.work_le,
  ``UniformFourth.work_poly, ``UniformLayout.eventually_ready, ``UniformLayout.polynomial,
  ``Uniform.lemma21, ``UniformLists.budget_poly, ``UniformLists.correct, ``UniformLists.polynomial,
  ``UniformPacket.level_eq, ``UniformPacket.scan_eq, ``UniformPacket.eval_eq,
  ``UniformPacket.evaluates, ``UniformPacket.correct, ``UniformPacket.packet_bound,
  ``UniformPacket.cap_poly, ``UniformPacket.budget_poly, ``UniformPacket.reflect_symm,
  ``UniformPacket.reflect_eq, ``UniformPacket.usable_eq, ``UniformPacket.registers_eq]

private meta def auditBlock120 : Array Name := #[
  ``UniformPacket.generated_safe, ``UniformPacket.value_eq, ``UniformPacketRaw.seed_eq,
  ``UniformPacketRaw.budget_poly, ``UniformPacketRaw.correct, ``UniformPacket.sum_cut,
  ``UniformPacket.term_eval, ``UniformPacket.term_safe, ``UniformPacket.term_ops,
  ``UniformPacket.weights_eval, ``UniformPacket.clock_eval, ``UniformPacket.penalty_eval,
  ``UniformPacket.weights_safe, ``UniformPacket.clock_safe, ``UniformPacket.penalty_safe,
  ``UniformPacket.weights_ops, ``UniformPacket.clock_ops, ``UniformPacket.penalty_ops,
  ``UniformPathDP.Fill.bound, ``UniformPathDP.init_cost, ``UniformPathDP.move_cost,
  ``UniformPathDP.update_cost, ``UniformPathDP.finish_cost, ``UniformPathDP.pair_length,
  ``UniformPathDP.draw_cost, ``UniformPathDP.mean_cost, ``UniformPathDP.combine_cost,
  ``UniformPathDP.stages_cost, ``UniformPathDP.work_le, ``UniformPathDP.work_poly_all,
  ``UniformPathDP.work_poly, ``UniformPathDP.polynomial, ``UniformPathDP.eventually_poly,
  ``UniformPathDP.cache_eq, ``UniformPathDP.Fill.run_eq, ``UniformPathDP.initial_eval,
  ``UniformPathDP.move_eval, ``UniformPathDP.update_eval, ``UniformPathDP.layer_eq,
  ``UniformPathDP.rho_eval, ``UniformPathDP.draw_eq, ``UniformPathDP.results_eq,
  ``UniformPathDP.mean_eval, ``UniformPathDP.run_eq, ``UniformPathDP.initial_safe,
  ``UniformPathDP.move_safe, ``UniformPathDP.update_safe, ``UniformPathDP.rho_safe,
  ``UniformPathDP.draw_safe, ``UniformPathDP.mean_safe, ``UniformPathDP.combine_safe,
  ``UniformPathDP.generate_safe, ``UniformPathDP.states_mem, ``UniformPathDP.states_length,
  ``UniformPre.isDegree_eval, ``UniformPre.frequency_eval, ``UniformPre.frequency_safe,
  ``UniformPre.frequency_ops, ``UniformPre.prefix_correct, ``UniformPre.correct,
  ``UniformPre.budget_poly, ``UniformProbe.work_le, ``UniformProbe.safe, ``UniformProbe.run_eq,
  ``UniformProbe.block_safe, ``UniformProbe.blockWork_le, ``UniformProbe.blockExpr_eval,
  ``UniformProbe.accept_iff, ``UniformProbe.accept_capped, ``UniformProbe.registers_ok,
  ``UniformProbe.body_safe, ``UniformProbe.scores_eq, ``UniformProbe.round_le,
  ``UniformProbe.body_le, ``UniformProbe.round_poly, ``UniformProbe.body_poly,
  ``UniformProbe.budget_poly, ``UniformProbe.seed_ok, ``UniformProbe.scale_ok,
  ``UniformProbe.ratio_ok, ``UniformProbe.left_ok, ``UniformProbe.right_ok,
  ``UniformProbe.update_eq, ``UniformProbe.init_agrees, ``UniformProbe.rowWork_le,
  ``UniformProbe.k_ok, ``UniformProbe.m_ok, ``UniformProbe.temp_ok, ``UniformProbe.project_ok,
  ``UniformProbe.turn_ok, ``UniformProbe.advance_ok, ``UniformProbe.score_ok,
  ``UniformProbe.shift_W, ``UniformProbe.shift_Q, ``UniformProbe.shift_A, ``UniformProbe.round_ok,
  ``UniformRaw.seed_le, ``UniformRaw.work_le, ``UniformRaw.work_direct, ``UniformRaw.full_bound,
  ``UniformRaw.uniform, ``UniformRaw.Cache.next_value, ``UniformRaw.Cache.next_safe,
  ``UniformRaw.Cache.next_work, ``UniformRaw.Cache.buffer_value, ``UniformRaw.Cache.buffer_safe,
  ``UniformRaw.Cache.buffer_work, ``UniformRaw.Cache.ops_pos, ``UniformRaw.Cache.cost_pos,
  ``UniformRaw.Cache.paid, ``UniformRaw.Cache.execute_value, ``UniformRaw.Cache.execute_safe,
  ``UniformRaw.Cache.execute_work, ``UniformRaw.Cache.execute_bound,
  ``UniformRaw.Cache.posterior_value, ``UniformRaw.Cache.posterior_safe,
  ``UniformRaw.Cache.posterior_work, ``UniformRaw.Cache.colors_value,
  ``UniformRaw.Cache.colors_safe, ``UniformRaw.Cache.colors_work, ``UniformRaw.Cache.setup_value,
  ``UniformRaw.Cache.setup_safe, ``UniformRaw.Cache.merge_value, ``UniformRaw.Cache.merge_safe,
  ``UniformRaw.Cache.stage_work, ``UniformRaw.Cache.finish_value, ``UniformRaw.Cache.finish_safe,
  ``UniformRaw.Cache.finish_work, ``UniformRaw.evaluate, ``UniformRaw.correct, ``UniformRaw.packet,
  ``UniformRaw.scaleCode_eval, ``UniformRaw.scaleCode_nonneg, ``UniformRaw.scale_eq,
  ``UniformRaw.rootCode_eval, ``UniformRaw.normalize_safe, ``UniformRaw.normalize_correct,
  ``UniformRaw.normalize_entries, ``UniformRaw.scaleCost, ``UniformRaw.normalize_work,
  ``UniformRaw.seed_eq, ``UniformRaw.stage_poly, ``UniformRaw.normalize_poly,
  ``UniformRaw.budget_poly, ``UniformRaw.center_eval, ``UniformRaw.average_eval,
  ``UniformRaw.assemble_eval, ``UniformRaw.matrix_eq, ``UniformRaw.weight_eq, ``UniformRaw.raw_eq]

private meta def auditBlock121 : Array Name := #[
  ``UniformRaw.stage_safe, ``UniformRaw.center_ops, ``UniformRaw.average_ops, ``UniformRaw.mean_ops,
  ``UniformRaw.assemble_ops, ``UniformRaw.stage_work, ``Uniform.theorem4_first,
  ``Uniform.theorem5_iii, ``Uniform.Threshold.floor_index, ``Uniform.Threshold.floor_eq,
  ``Uniform.Threshold.floor_safe, ``Uniform.Threshold.floor_ops, ``Uniform.Threshold.r_eq,
  ``Uniform.Threshold.u_eq, ``Uniform.Threshold.w_eq, ``Uniform.Threshold.threshold_eq,
  ``Uniform.Threshold.safe, ``Uniform.Threshold.work_quadratic, ``Uniform.Threshold.work_le,
  ``Uniform.Threshold.budget_eval, ``Uniform.Threshold.gap_eval, ``Uniform.Threshold.scaleFrom_eval,
  ``Uniform.Threshold.scale_eval, ``Uniform.Threshold.budget_safe, ``Uniform.Threshold.gap_safe,
  ``Uniform.Threshold.scaleFrom_safe, ``Uniform.Threshold.scale_safe, ``Uniform.Threshold.gap_ops,
  ``Uniform.Threshold.budget_ops, ``Uniform.Threshold.scaleFrom_ops, ``Uniform.Threshold.scale_ops,
  ``UniformTrialRow.prepare_poly, ``UniformTrialRow.polynomial, ``UniformTrialRow.work_le,
  ``UniformTrialRow.correct, ``UniformVec.Vec.mono, ``UniformVec.Mat.mono, ``UniformVec.Vec.inner,
  ``UniformVec.Mat.apply, ``UniformVec.Mat.adj, ``UniformVec.Vec.smul, ``UniformVec.Vec.sub,
  ``UniformVec.Mat.mul, ``UniformVec.Mat.trace, ``UniformVec.oneMat_ok, ``UniformVec.mat_cut,
  ``UniformVec.Vec.norm, ``UniformVec.Vec.branch, ``UniformVec.Mat.coordinate,
  ``UniformVec.Vec.unit, ``UniformVec.Vec.normal, ``UniformVec.S.mono, ``UniformVec.S.congr,
  ``UniformVec.S.var, ``UniformVec.S.zero, ``UniformVec.S.one, ``UniformVec.constNat_ok,
  ``UniformVec.S.add, ``UniformVec.S.sub, ``UniformVec.S.mul, ``UniformVec.S.branch,
  ``UniformVec.S.sum, ``UniformVec.S.root, ``UniformVec.S.inv, ``UniformVec.S.div,
  ``UniformVec.poly_inv, ``UniformVec.poly_root, ``UniformVec.poly_dot, ``UniformVec.poly_coord,
  ``UniformVec.poly_select, ``UniformVec.poly_unit, ``UniformVec.poly_norm, ``UniformVec.dot_mono,
  ``UniformVec.rootCost_mono, ``UniformVec.invCost_mono, ``UniformVec.coordCost_mono,
  ``UniformVec.selectCost_mono, ``UniformVec.unitCost_mono, ``UniformVec.normCost_mono,
  ``UniformWalk.Implements.event_output, ``UniformWalk.Implements.candidate_cost,
  ``UniformWalk.lemma18_bits_fitted_uniform, ``UniformWalk.prepare_correct,
  ``UniformWalk.prepare_bound, ``UniformWalk.lemma18_bits_true_uniform,
  ``UniformWalk.Known.prepare_correct, ``UniformWalk.Known.prepare_bound,
  ``UniformWalk.Known.weight_eval, ``UniformWalk.Known.row_eval, ``UniformWalk.Known.select_eval,
  ``UniformWalk.Known.weight_safe, ``UniformWalk.Known.select_safe, ``UniformWalk.Known.weight_cost,
  ``UniformWalk.Known.row_cost, ``UniformWalk.Known.select_cost, ``UniformWalk.Known.degree_eval,
  ``UniformWalk.Known.degree_lt, ``UniformWalk.Known.bits_le, ``UniformWalk.Known.generate_correct,
  ``UniformWalk.Known.generate_bound, ``UniformWalk.Known.polynomial, ``UniformWalk.setup,
  ``UniformWalk.bits_eq, ``UniformWalk.bits_le, ``UniformWalk.raw_safe, ``UniformWalk.raw_cost,
  ``UniformWalk.raw_eq, ``UniformWalk.with_raw, ``Path.Approx.dyadic_guarantee,
  ``Path.Raw.dyadic_bits, ``UniformWalk.generate_correct, ``UniformWalk.generate_bound,
  ``UniformWalk.polynomial]

private meta def auditBlock122 : Array Name := #[
  ``UniformTrial.first_eq, ``Uniform.lemma14, ``Uniform.lemma7_i]

private meta def auditBlock123 : Array Name := #[
  ``UniformWalk.lemma18_bits_rate_uniform, ``UniformWalk.Rate.row_pos, ``UniformWalk.Rate.row_sum,
  ``UniformWalk.Rate.row_error, ``UniformWalk.Rate.base_eval, ``UniformWalk.Rate.base_safe,
  ``UniformWalk.Rate.base_ops, ``UniformWalk.Rate.rates_eval, ``UniformWalk.Rate.bits_le,
  ``UniformWalk.Rate.generate_bound, ``UniformWalk.Rate.polynomial, ``UniformWalk.Rate.weight_eval,
  ``UniformWalk.Rate.row_eval, ``UniformWalk.Rate.select_eval, ``UniformWalk.Rate.select_safe,
  ``UniformWalk.Rate.prepare_correct, ``UniformWalk.Rate.penalty_pos,
  ``UniformWalk.Rate.total_error, ``UniformWalk.Rate.word_error, ``UniformWalk.Rate.transfer,
  ``UniformWalk.Rate.conditional_error, ``UniformWalk.Rate.measurable_failure,
  ``UniformWalk.Rate.graph_error, ``UniformWalk.Rate.generate_correct,
  ``UniformWalk.Rate.implements, ``UniformWalk.Rate.Implements.event_output,
  ``UniformWalk.Rate.Implements.candidate_cost]

private meta def auditBlock124 : Array Name := #[
  ``UniformDesign.input_eq, ``UniformDesign.fit_eq, ``UniformDesign.fitSafe_iff,
  ``UniformDesign.load_eq, ``UniformDesign.Degrees.evaluate_eq, ``UniformDesign.lemma21,
  ``UniformDesign.Five.trial_eq, ``UniformDesign.Five.domain_iff, ``UniformDesign.Five.answer_eq,
  ``UniformDesign.Five.evaluate_eq, ``UniformDesign.Five.code_eq, ``UniformDesign.Four.paths_eq,
  ``UniformDesign.Four.domain_iff, ``UniformDesign.Four.evaluate_eq, ``UniformDesign.Four.code_eq,
  ``UniformDesign.Lists.source_eq, ``UniformDesign.Lists.visit_eq, ``UniformDesign.Lists.scan_eq,
  ``UniformDesign.Lists.evaluate_eq, ``UniformDesign.posterior_eq, ``UniformDesign.setup_eq,
  ``UniformDesign.execute_eq, ``UniformDesign.theorem4_first, ``UniformDesign.theorem5_iii]

private meta def auditBlock125 : Array Name := #[
  ``UniformTotal.test_eval, ``UniformTotal.test_safe, ``UniformTotal.test_work,
  ``UniformTotal.preliminary, ``UniformTotal.bound, ``UniformTotal.extend_eq,
  ``UniformTotal.no_draw, ``UniformTotal.risk_eq, ``UniformTotal.success_of_failure,
  ``UniformTotal.enlarge_pos, ``UniformTotal.extend_accuracy, ``UniformTotal.failure_of_risk,
  ``UniformTotal.single_eq, ``UniformTotal.five_correct, ``UniformTotal.arc,
  ``UniformTotal.theorem4_first, ``UniformTotal.rate_nonneg, ``UniformTotal.covers_unit,
  ``UniformTotal.one_prob, ``UniformTotal.full_accuracy, ``UniformTotal.lemma21,
  ``UniformTotal.lemma18_known, ``UniformTotal.lemma18_fitted, ``UniformTotal.theorem5_iii,
  ``UniformTotal.Walk.board_bound]

private meta def auditBlock126 : Array Name := #[
  ``UniformTotal.valid_one, ``UniformTotal.valid_size, ``UniformTotal.eventually_valid,
  ``UniformTotal.observed_probability, ``UniformTotal.experiment_probability,
  ``UniformTotal.probability_laws, ``UniformTotal.trial_steps,
  ``UniformTotal.accepted_measurable, ``UniformTotal.trial_probability, ``UniformTotal.lemma14]

run_cmd do
  let results := #[
    auditBlock0, auditBlock1, auditBlock2, auditBlock3, auditBlock4, auditBlock5, auditBlock6,
    auditBlock7, auditBlock8, auditBlock9, auditBlock10, auditBlock11, auditBlock12, auditBlock13,
    auditBlock14, auditBlock15, auditBlock16, auditBlock17, auditBlock18, auditBlock19,
    auditBlock20, auditBlock21, auditBlock22, auditBlock23, auditBlock24, auditBlock25,
    auditBlock26, auditBlock27, auditBlock28, auditBlock29, auditBlock30, auditBlock31,
    auditBlock32, auditBlock33, auditBlock34, auditBlock35, auditBlock36, auditBlock37,
    auditBlock38, auditBlock39, auditBlock40, auditBlock41, auditBlock42, auditBlock43,
    auditBlock44, auditBlock45, auditBlock46, auditBlock47, auditBlock48, auditBlock49,
    auditBlock50, auditBlock51, auditBlock52, auditBlock53, auditBlock54, auditBlock55,
    auditBlock56, auditBlock57, auditBlock58, auditBlock59, auditBlock60, auditBlock61,
    auditBlock62, auditBlock63, auditBlock64, auditBlock65, auditBlock66, auditBlock67,
    auditBlock68, auditBlock69, auditBlock70, auditBlock71, auditBlock72, auditBlock73,
    auditBlock74, auditBlock75, auditBlock76, auditBlock77, auditBlock78, auditBlock79,
    auditBlock80, auditBlock81, auditBlock82, auditBlock83, auditBlock84, auditBlock85,
    auditBlock86, auditBlock87, auditBlock88, auditBlock89, auditBlock90, auditBlock91,
    auditBlock92, auditBlock93, auditBlock94, auditBlock95, auditBlock96, auditBlock97,
    auditBlock98, auditBlock99, auditBlock100, auditBlock101, auditBlock102, auditBlock103,
    auditBlock104, auditBlock105, auditBlock106, auditBlock107, auditBlock108, auditBlock109, auditBlock110, auditBlock111, auditBlock112, auditBlock113, auditBlock114, auditBlock115, auditBlock116, auditBlock117, auditBlock118, auditBlock119, auditBlock120, auditBlock121, auditBlock122, auditBlock123, auditBlock124, auditBlock125, auditBlock126].flatten
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in results do
    let info ← getConstInfo name
    unless ← Elab.Command.liftTermElabM (Meta.isProp info.type) do
      throwError "{name} is not a proposition"
    for ax in ← collectAxioms name do
      unless allowed.contains ax do
        throwError "{name} depends on {ax}"
  logInfo m!"Checked the axiom dependencies of {results.size} theorems."
