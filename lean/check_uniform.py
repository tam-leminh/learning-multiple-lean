"""Check the proof routes for the uniform arithmetic programs after kernel replay."""

from check_dependencies import read_edges, trace
from check_sources import source_index, check_audit, require


def main():
    index = source_index()
    check_audit(index)
    prefix = "GraphClustering."
    edges, proofs = read_edges({prefix + n: loc for n, loc in index.items()})

    def check(name, via, exclude=()):
        for item in (name, *via, *exclude):
            require(item in index, f"Unknown public theorem {item}")
        reached = trace([prefix + name], edges).keys()
        for item in via:
            require(prefix + item in reached, f"{name} misses {item}")
        for item in exclude:
            require(prefix + item not in reached, f"{name} uses {item}")
        print(f"{name} reaches {len(reached & proofs)} theorem constants. "
              f"Checked {len(via)} required and {len(exclude)} excluded dependencies.")

    check("Uniform.Score.lemma31", [
        "Uniform.Score.run_eq", "Uniform.Score.run_safe", "Uniform.Score.work_le",
        "Uniform.Score.numRun_eq", "Uniform.Score.denRun_eq", "Uniform.outer_cert",
        "Uniform.Interpolation.generate_correct", "Uniform.Interpolation.generate_safe",
        "Uniform.Interpolation.generate_cost", "Cycle.Compute.FeatureProgram.generate_weights",
        "Cycle.Compute.FeatureProgram.Plan.execute_eq", "Cycle.Compute.FeatureProgram.Plan.charge_le",
        "Cycle.Compute.W_den_table",
    ], ["Cycle.lemma31", "Cycle.Compute.fits_W_den", "Cycle.Compute.ridge_decomp"])
    check("UniformDyadic.pass_correct", [
        "UniformDyadic.graph_posterior", "UniformDyadic.path_posterior",
        "UniformDyadic.selectExpr_eval", "UniformDyadic.auxExpr_eval",
        "UniformGrid.dyadic_fit", "UniformBits.endpointExpr_eval",
    ], ["GraphSample.BitPosterior.lookup"])
    check("UniformDyadic.pass_poly", [
        "UniformDyadic.graphPosterior_poly", "UniformDyadic.pathPosterior_poly",
        "UniformDyadic.selectExpr_ops", "UniformDyadic.auxExpr_ops",
        "UniformBits.endpointExpr_cost", "UniformGrid.program_work",
    ])
    check("UniformTrial.scan_eq", ["Uniform.trials_order", "UniformTrial.trial",
          "UniformTrialCandidate.expr_eval", "UniformTrial.keep_iff", "UniformTrial.report_eq"],
          ["TrialCost.table"])
    check("UniformTrial.scan_bound", ["Uniform.trials_count", "UniformTrial.polynomial",
          "UniformTrialCandidate.expr_ops"])
    check("Uniform.Horizon.run_eq", ["Uniform.Horizon.program_eval"])
    check("theorem4_first", ["CandidateNet.Work.Implements.canonical_sweep"])
    for result in ("theorem4_first", "theorem5_iii"):
        check(result, ["UniformFit.fit_joint", "UniformFit.fit_certificate",
                       "UniformGrid.dyadic_fit", "UniformFit.fit_estimation"])

    check("Uniform.lemma21", [
        "UniformLists.polynomial", "UniformPre.prefix_correct", "UniformGrid.dyadic_fit",
        "UniformCandidate.correct", "UniformCandidate.rows_spec", "UniformCandidate.polynomial",
        "UniformCandidate.Energy.generate_eval", "UniformCandidate.separates",
        "Uniform.Horizon.run_eq", "Uniform.Horizon.program_ops",
    ], ["CandidateNet.Setup.program", "CandidateNet.preprocess", "lemma21"])

    walk = ["UniformWalk.setup", "UniformColors.generate_eval", "UniformPathDP.run_eq",
            "UniformPathDP.work_poly_all", "Path.Raw.success_of_guarantee",
            "UniformBits.endpointExpr_eval", "UniformDyadic.selectExpr_eval"]
    old_walk = ["Path.Raw.full_cost", "GraphSample.BitPosterior.lookup", "Path.Raw.fit_lookup"]
    check("UniformWalk.lemma18_bits_fitted_uniform", walk + [
        "UniformWalk.generate_correct", "UniformWalk.generate_bound",
        "UniformFit.fit_joint", "UniformDyadic.graph_posterior",
    ], old_walk)
    check("UniformWalk.lemma18_bits_true_uniform", walk + [
        "UniformWalk.Known.generate_correct", "UniformWalk.Known.generate_bound",
        "UniformWalk.Known.select_eval", "Path.Approx.lemma18_algorithm_true",
    ], old_walk)

    rate = ["UniformWalk.Rate." + n for n in (
        "transfer", "graph_error", "conditional_error", "word_error", "total_error", "row_error",
        "implements", "generate_correct", "generate_bound", "base_eval", "base_safe",
        "base_ops", "polynomial")]
    check("UniformWalk.lemma18_bits_rate_uniform", walk + rate + [
        "NetEval.approxPosterior_error", "Path.Approx.lemma18_algorithm_true",
    ], old_walk + ["UniformWalk.Known.generate_correct", "UniformWalk.Known.prepare_correct"])

    common = ["UniformLayout.eventually_ready", "UniformLayout.polynomial",
              "UniformColors.Cutoff.program_run", "UniformColors.setup_bound",
              "UniformPre.correct", "UniformPre.budget_poly", "UniformGrid.dyadic_fit",
              "UniformRaw.correct", "UniformRaw.work_direct", "UniformRaw.budget_poly",
              "UniformRaw.Cache.execute_value", "UniformRaw.Cache.execute_safe",
              "UniformRaw.Cache.execute_bound", "UniformRaw.seed_le",
              "UniformDyadic.pass_correct", "UniformDyadic.pass_poly",
              "UniformPathDP.run_eq", "UniformPathDP.polynomial",
              "UniformColors.generate_eval", "UniformColors.work_direct"]
    # Test the two computation theorems independently. Their statistical
    # applications can share earlier statistical lemmas and their proofs.
    old = ["GraphSample.BitPosterior.lookup", "CandidateNet.preprocess",
           "CandidateNet.Setup.program", "GraphPacket.packet", "GraphPacket.table_exists",
           "GraphSweepCost.build", "TrialMachine.build", "TrialCost.table"]
    four = ["UniformFour.correct", "UniformFour.code_eq", "UniformFour.polynomial",
            "UniformCandidate.correct", "UniformCandidate.rows_size", "UniformCandidate.polynomial",
            "UniformPacketRaw.correct", "UniformPacketRaw.budget_poly", "UniformRaw.packet",
            "UniformPacket.correct", "UniformPacket.clock_eval", "UniformPacket.penalty_eval",
            "Uniform.Score.lemma31", "Uniform.Horizon.run_eq"]
    check("UniformFour.full", common + four, old + ["Cycle.lemma31"])
    five = ["UniformFive.correct", "UniformFive.code_eq", "UniformFive.work_le",
            "UniformFive.polynomial", "UniformTrial.scan_eq", "UniformTrial.first_eq",
            "UniformTrial.scan_bound", "UniformTrialRow.correct", "UniformTrialRow.work_le",
            "UniformDecision.run_eq", "UniformDecision.safe", "UniformDecision.work_le",
            "Uniform.Threshold.r_eq", "Uniform.Threshold.work_quadratic",
            "UniformFourth.run_eq", "UniformAttenuation.run_eq", "UniformProbe.run_eq",
            "UniformClip.eval_eq", "UniformClip.work_le_six", "UniformProbe.work_le"]
    check("UniformFive.full", common + five, old)
    check("Uniform.lemma7_i", ["UniformFour.full", "GraphRandom.arc"])
    check("Uniform.lemma14", ["lemma14", "UniformFive.full",
          "TrialSearch.Plan.Valid.steps_le", "UniformTrial.first_eq"])
    check("Uniform.theorem4_first", ["Uniform.lemma7_i", "UniformFour.full",
          "GraphRandom.arc", "UniformFit.fit_joint", "Uniform.Score.lemma31"],
          ["theorem4_first", "GraphSweepCost.build"])
    check("Uniform.theorem5_iii", ["TrialSearch.statistical", "UniformFive.full",
          "UniformFit.fit_joint", "TrialSearch.Plan.Valid.steps_le", "UniformTrial.scan_eq"],
          ["theorem5_iii", "TrialMachine.build"])

    design = ["UniformDesign." + n for n in (
        "input_eq", "fit_eq", "fitSafe_iff", "posterior_eq", "setup_eq", "execute_eq")]
    check("UniformDesign.theorem4_first", design + [
        "Uniform.lemma7_i", "UniformFour.full", "Uniform.Score.lemma31",
        "UniformDesign.Four.evaluate_eq", "UniformDesign.Four.domain_iff",
        "UniformDesign.Four.paths_eq", "UniformDesign.Lists.evaluate_eq",
        "UniformDesign.Lists.scan_eq", "UniformDesign.Lists.visit_eq",
    ], ["theorem4_first", "GraphSweepCost.build"])
    check("UniformDesign.theorem5_iii", design + [
        "Uniform.lemma14", "UniformFive.full", "TrialSearch.Plan.Valid.risk",
        "TrialSearch.Plan.Valid.uniform_risk", "UniformDesign.Five.evaluate_eq",
        "UniformDesign.Five.domain_iff", "UniformDesign.Five.trial_eq",
    ], ["theorem5_iii", "TrialMachine.build"])
    check("UniformDesign.lemma21", [
        "Uniform.lemma21", "UniformDesign.Degrees.evaluate_eq",
        "UniformDesign.Lists.evaluate_eq", "UniformDesign.Lists.scan_eq",
    ], ["CandidateNet.Setup.program", "CandidateNet.preprocess", "lemma21"])

    # Lean can use definitional equality without retaining a named rfl
    # proof in the final term. Check both expressions in each replayed
    # equality, and that the main result uses the finite-input definition.
    def identity(result, name, left, right):
        require(name in index and prefix + name in proofs, f"Missing equality {name}")
        refs = trace([prefix + name], edges)
        for item in (left, right):
            require(prefix + item in refs, f"{name} misses {item}")
        require(prefix + left in trace([prefix + result], edges), f"{result} misses {left}")

    four_result, five_result = "UniformDesign.theorem4_first", "UniformDesign.theorem5_iii"
    identity(four_result, "UniformDesign.Four.code_eq", "UniformDesign.Four.code",
             "UniformFour.code")
    identity(five_result, "UniformDesign.Five.code_eq", "UniformDesign.Five.code",
             "UniformFive.code")
    identity(five_result, "UniformDesign.Five.answer_eq", "UniformDesign.Five.answer",
             "UniformTrial.answer")
    for result in (four_result, five_result, "UniformDesign.lemma21"):
        identity(result, "UniformDesign.load_eq", "UniformDesign.load", "UniformTrial.load")
    print("Checked both sides and usage of the four definitional equalities.")

    branch = ["UniformTotal.bound", "UniformTotal.test_eval", "UniformTotal.test_safe",
              "UniformTotal.test_work", "UniformTotal.preliminary"]
    probability = ["UniformTotal." + n for n in (
        "probability_laws", "eventually_valid", "valid_size",
        "experiment_probability", "observed_probability")]
    check("UniformTotal.theorem4_first", branch + probability + [
        "UniformDesign.theorem4_first", "UniformTotal.arc", "UniformTotal.risk_eq",
        "UniformTotal.extend_eq", "GraphSample.attains",
    ], ["theorem4_first", "GraphSweepCost.build"])
    check("UniformTotal.theorem5_iii", branch + probability + [
        "UniformDesign.theorem5_iii", "UniformTotal.five_correct", "UniformTotal.full_accuracy",
        "UniformTotal.failure_of_risk", "UniformTotal.extend_accuracy",
        "UniformTotal.success_of_failure", "UniformTotal.one_prob", "UniformTotal.valid_one",
        "UniformTotal.covers_unit",
        "UniformTotal.no_draw", "UniformTotal.extend_eq", "UniformTotal.rate_nonneg",
    ], ["theorem5_iii", "TrialMachine.build"])
    check("UniformTotal.lemma14", branch + probability + [
        "lemma14", "UniformFive.full", "UniformDesign.Five.evaluate_eq",
        "UniformTotal.five_correct", "UniformTotal.trial_steps", "TrialSearch.dyadic_le_one",
        "UniformTotal.trial_probability", "UniformTotal.accepted_measurable",
        "TrialSearch.Plan.Valid.probability", "TrialSearch.Plan.Valid.returns",
        "TrialSearch.Plan.Valid.covariance", "UniformTrial.first_eq",
    ], ["TrialMachine.build", "TrialSearch.Plan.Valid.steps_le"])
    check("UniformTotal.lemma21", branch + [
        "UniformDesign.lemma21", "UniformCandidate.rows_length", "UniformCandidate.rows_spec",
    ], ["CandidateNet.Setup.program", "CandidateNet.preprocess", "lemma21"])
    for suffix, source in (("known", "rate"), ("fitted", "fitted")):
        check("UniformTotal.lemma18_" + suffix, branch + [
            "UniformTotal.Walk.board_bound", "UniformWalk.with_raw", "UniformWalk.raw_cost",
            f"UniformWalk.lemma18_bits_{source}_uniform",
        ], old_walk)

    # These are declarations of programs. Check the generator references as
    # well as the theorem dependencies so that the tests distinguish the two.
    def generator(name, via):
        require(prefix + name in edges, f"Missing generator {name}")
        reached = trace([prefix + name], edges).keys()
        for item in via:
            require(prefix + item in reached, f"{name} is missing {item}")
        print(f"{name} uses the {len(via)} checked component generators.")

    generator("UniformWalk.Rate.generate", [
        "UniformWalk.Rate.base", "UniformWalk.Known.generate",
        "UniformColors.generate", "UniformPathDP.generate"])
    generators = ["UniformPre.generate", "UniformRaw.generate", "UniformColors.generate",
                  "UniformPathDP.generate", "UniformGrid.program"]
    generator("UniformFour.generate", generators + [
        "UniformCandidate.generate", "UniformPacketRaw.generate",
        "UniformPacket.generate", "Uniform.Score.generate"])
    generator("UniformFive.generate", generators + [
        "UniformTrialRow.generate", "UniformDecision.generate", "Uniform.Threshold.generate",
        "UniformProbe.program", "UniformClip.program"])

    # These roots are the algorithms themselves. The correspondence proofs
    # above also refer to the abstract class and the statistical experiment.
    def operational(name, via):
        root = prefix + (name if name.startswith('UniformTotal.') else 'UniformDesign.' + name)
        require(root in edges, f"Missing program {root}")
        reached = trace([root], edges).keys()
        for item in via:
            require(prefix + item in reached, f"{root} is missing {item}")
        for item in ("Inference.Classes", "CandidateNet.Setup", "LocalLaw.Population",
                     "UniformDesign.constants", "GraphSample.BitPosterior.lookup"):
            require(prefix + item in edges, f"Missing reference declaration {item}")
            require(prefix + item not in reached, f"{root} depends on {item}")
        print(f"{name} uses a finite design. Checked {len(reached)} declarations.")

    runtime = ["UniformDesign.fit", "UniformDesign.load", "UniformDesign.execute",
               "UniformDesign.posterior", "UniformDesign.input"]
    operational("Four.code", ["UniformFour.generate", "UniformColors.Cutoff.run"])
    operational("Five.code", ["UniformFive.generate", "UniformColors.Cutoff.run"])
    operational("Four.evaluate", runtime + ["UniformDesign.Lists.scan", "UniformPacket.scan"])
    operational("Five.evaluate", runtime + ["UniformDesign.Five.trial", "UniformDecision.Program.run"])
    operational("Degrees.evaluate", ["UniformDesign.Lists.scan", "UniformDesign.Degrees.estimate"])
    small = ["UniformTotal.branch", "UniformTotal.test"]
    for name in ("Four", "Five"):
        operational("UniformTotal." + name.lower(), small + runtime + [
            f"UniformDesign.{name}.evaluate", f"UniformDesign.{name}.code",
            f"Uniform{name}.generate"])
    operational("UniformTotal.lists", small + ["UniformDesign.Degrees.evaluate",
                                              "UniformLists.generate"])
    operational("UniformTotal.Walk.known", small + ["UniformWalk.Rate.generate",
                                                   "UniformWalk.Rate.Program.run"])
    operational("UniformTotal.Walk.fitted", small + ["UniformWalk.generate",
                                                    "UniformWalk.Program.run"])


if __name__ == "__main__":
    main()
