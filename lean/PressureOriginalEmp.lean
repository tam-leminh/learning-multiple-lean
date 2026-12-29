module
public import PressureOriginalEmpMoment

/-! The original empirical restriction of Lemma 25 holds with arbitrarily
high probability for a sufficiently large fixed constant K. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Filter
open scoped ENNReal Topology

variable {ℓ n : ℕ} {P : Population ℓ} {R K : ℝ}

theorem Emp_iff (P : Population ℓ) (v : Vertex n ℓ) (ε : ℝ) :
    Emp P v ε ↔ ∀ S, empPart P S v ≤ ε := Iff.rfl

theorem Emp_measurable (P : Population ℓ) (n : ℕ) (ε : ℝ) :
    MeasurableSet {v : Vertex n ℓ | Emp P v ε} := by
  simp_rw [Emp_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun S => measurableSet_le (empPart_meas P n S) measurable_const

/-- Chebyshev bound at any positive tolerance, with a constant depending
only on the parameter box. -/
theorem Emp_tail [NeZero ℓ] (h : Empirical.Regime P n R) {ε : ℝ} (hε : 0 < ε) :
    Empirical.law P n {v | ¬ Emp P v ε} ≤ ENNReal.ofReal (empRisk R / (n * ε^2)) := by
  have := h.prob
  have hn := h.pos
  let A (S : Finset ℕ) := {v : Vertex n ℓ | ε < empPart P S v}
  have hd : Directed (· ⊆ ·) A := by
    have hm : Monotone A := by
      intro S T hST v hv
      change ε < empPart P T v
      change ε < empPart P S v at hv
      exact hv.trans_le (sum_le_sum_of_subset_of_nonneg hST fun k _ _ =>
        mul_nonneg (sq_nonneg _) (thresholdAbs_nn P v k))
    exact hm.directed_le
  rw [show {v : Vertex n ℓ | ¬ Emp P v ε} = ⋃ S, A S by
    ext v; simp [A,Emp_iff], hd.measure_iUnion]
  refine iSup_le fun S => ?_
  have hm := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun v => sq_nonneg (empPart P S v))
    (empPart_integrable_sq h S) (ε^2)
  refine le_trans (measure_mono (show A S ⊆ {v | ε^2 ≤ empPart P S v ^ 2} from
    fun v hv => pow_le_pow_left₀ hε.le (show ε < empPart P S v from hv).le 2)) ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def]
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hε)
  exact (hm.trans (empPart_second h S)).trans_eq (by field_simp)

theorem Emp_bound [NeZero ℓ] (h : Empirical.Regime P n R) (hK : 0 < K) :
    Empirical.law P n {v | ¬ Emp P v (K / √n)} ≤ ENNReal.ofReal (empRisk R / K^2) := by
  have hn := h.pos
  refine (Emp_tail h (by positivity : 0 < K / √n)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)),
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

theorem Emp_high_probability (hR : 1 ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ (ℓ n : ℕ) [NeZero ℓ] (P : Population ℓ),
      Empirical.Regime P n R →
        Empirical.law P n {v | ¬ Emp P v (K / √n)} ≤ ENNReal.ofReal ε := by
  have hr := empRisk_pos hR
  let K := √(empRisk R / ε)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K,hK,fun _ _ _ _ h => (Emp_bound h hK).trans_eq ?_⟩
  unfold K
  rw [Real.sq_sqrt (by positivity : 0 ≤ empRisk R / ε)]
  congr 1
  field_simp

end GraphClustering.Pressure.Original
end
