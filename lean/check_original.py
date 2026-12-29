"""Check the proof routes for the manuscript derivations after kernel replay."""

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

    check("Cycle.Sharp.lemma22",
          ["Cycle.Diag." + n for n in ("sharpEstimate", "diagram70",
                                        "sharp_excess_eq", "unit_raw")],
          ["Cycle.Diag.raw_le", "Cycle.lemma22"])
    field = ["Pressure.Original." + n for n in (
        "integrated_point", "Emp.integrated_le_F", "Emp.logCosh_error", "F_bound",
        "Law.max_square_jensen", "Law.max_deriv_jensen", "Law.error_lintegral",
        "postMean_le_field")]
    field += ["PairCount.Original." + n for n in ("histogram_at", "pairing_local", "pairing_far")]
    for result in ("lemma25", "lemma25_recovery"):
        check("Likelihood.Original." + result,
              field + ["Pressure.Original.Emp_high_probability",
                       "Pressure.Original.far_error_sum_direct", "Pressure.Original.retained_uniform"],
              ["Likelihood." + result, "Pressure.retained_bound"])
    check("Likelihood.Original.split_angle",
          field + ["Pressure.Original.postMean_split", "Pressure.Original.far_error_sum",
                   "Likelihood.Original.decay_both"])
    check("PairCount.Original.histogram_from_atoms",
          ["PairCount.Original.denominator", "PairCount.Original.numerator"])

    # New manuscript route. Check actual use of the two conditional
    # distributions and the split angular density in both conclusions.
    paper_field = [n for n in field if n.startswith("Pressure.") and
                   n != "Pressure.Original.postMean_le_field"]
    paper_field += ["Pressure.Paper." + n for n in
                    ("postMean_le_field", "postMean_split", "far_tail", "far_error_sum")]
    paper_field += ["PairCount.Paper." + n for n in
                    ("pairing_bound", "histogram_at", "numerator", "numerator_global",
                     "mixture_expansion", "mixture_bound", "uniform_atom_le", "bin_lower_tail")]
    paper_field += ["PairCount.Original." + n for n in
                    ("paper_denominator", "fair_factorization", "fair_stirling", "spin_loss", "spinSize_departure_le")]
    paper_field += ["Likelihood.Original.decay_both", "Pressure.Original.Emp_high_probability",
                    "Likelihood.Paper.angular", "Likelihood.Paper.density25"]
    bypass = ["PairCount.pair_bound", "PairCount.mixed_hit", "PairCount.Original.histogram_at",
              "Pressure.Original.far_error_sum_direct", "Pressure.Original.retained_uniform",
              "Pressure.retained_bound"]
    for result in ("lemma25", "lemma25_recovery"):
        check("Likelihood.Paper." + result, paper_field,
              bypass + ["Likelihood." + result, "Likelihood.Original." + result])


if __name__ == "__main__":
    main()
