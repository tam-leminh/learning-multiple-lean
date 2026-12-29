module

public import FixedDirection
public import CycleFixedVariance

/-! Conditional variance of the fixed-order score in the network experiment.
The estimate holds uniformly on the truncated direction event. -/

@[expose] public section
open ProbabilityTheory Filter Topology Finset
open GraphClustering.Cycle GraphClustering.PairTest

namespace GraphClustering.LocalLaw

/-- The discrepancy above the trace expression can be made arbitrarily small
for any fixed maximum order and fixed bounds on the rows and aspect ratio. -/
theorem fixed_conditional_variance_delta {ℓ : ℕ} (M D : ℕ) (hD : 1 ≤ D)
    {ν : ℝ} (hν : 0 ≤ ν) (ε : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → n ≤ D*p → p ≤ D*n →
      ∀ H : Path.Mat n, H.IsSymm →
      (∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ D) →
      (∀ i j, |H i j| ≤ (D : ℝ)) →
      ∀ v : Vertex n ℓ, (∀ i, v.2 i ≤ 2) → ∀ w ∈ fixedDirection M n p ε,
        variance (fun z => weightedScore M (fun _ => 1) H (noiseMatrix z +
            shift (cycleScale (Fin n) (Fin p)) ν (loadingVector v) (unitDirection w)))
          (noise (Fin n × Fin p)) ≤ weightedMean M (fun _ => 1) (Path.Z H) + δ := by
  obtain ⟨C, _, hC⟩ := fixed_variance_bound M D hD
  have h := (directionCut_rate M (shiftConstant D ν)).const_mul C
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually (gt_mem_nhds hδ)] with n hn hrate
  intro p hp hnp hpn H hH hrow hw v hv w hdir
  have hd := one_le_mul_of_one_le_of_one_le (shiftConstant_ge_one D ν) (directionCut_ge_one M hn)
  have hnp' : (n : ℝ) ≤ (D : ℝ)*p := by exact_mod_cast hnp
  apply (hC hn hp hnp hpn H hH hrow hw _ hd _ (fixed_shift_bound hn hnp' hν hv hdir)).trans
  refine add_le_add (le_of_eq ?_) ?_
  · simp only [weightedMean, Path.Z, pow_two]
    exact sum_congr rfl fun _ _ => by ring
  · rw [mul_div_assoc]
    exact le_of_lt hrate

theorem fixed_conditional_variance {ℓ : ℕ} (M D : ℕ) (hD : 1 ≤ D)
    {ν : ℝ} (hν : 0 ≤ ν) (ε : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, 0 < p → n ≤ D*p → p ≤ D*n →
      ∀ H : Path.Mat n, H.IsSymm →
      (∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ D) →
      (∀ i j, |H i j| ≤ (D : ℝ)) →
      ∀ v : Vertex n ℓ, (∀ i, v.2 i ≤ 2) → ∀ w ∈ fixedDirection M n p ε,
        variance (fun z => weightedScore M (fun _ => 1) H (noiseMatrix z +
            shift (cycleScale (Fin n) (Fin p)) ν (loadingVector v) (unitDirection w)))
          (noise (Fin n × Fin p)) ≤ weightedMean M (fun _ => 1) (Path.Z H) + 1 :=
  fixed_conditional_variance_delta M D hD hν ε zero_lt_one

end GraphClustering.LocalLaw
