module
public import PressureOriginalEmpBase

/-! Joint measurability and boundedness of the threshold discrepancy. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Filter
open scoped ENNReal Topology

variable {ℓ n : ℕ} {P : Population ℓ} {R K : ℝ}

def gap (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) (F : ℝ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * (∑ i, if Empirical.deg v i = k then F (v.2 i) else 0) -
    ∑ a, P.η.1 a * Degree.phi (P.η.2 a) k * ∫ b, F b ∂P.b a

def threshold (t b : ℝ) : ℝ := if t ≤ √b then 1 else 0

theorem U_eq_gap (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) (t : ℝ) :
    U P v k t = gap P v k (threshold t) := by
  simp only [U,gap,threshold,ite_and]

theorem gap_bound (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) {F : ℝ → ℝ}
    (hF : ∀ b, |F b| ≤ 1) :
    |gap P v k F| ≤ (n : ℝ)⁻¹ * n + ∑ a, |P.η.1 a * Degree.phi (P.η.2 a) k| := by
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hh : (∑ _ : Fin n, (1:ℝ)) = n := by simp
    refine le_trans ?_ hh.le
    refine sum_le_sum fun i _ => ?_
    split
    · exact hF _
    · norm_num
  · refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun b => ?_)).trans_eq ?_
    · rw [Real.norm_eq_abs]; exact hF _
    · simp

theorem U_bound (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) (t : ℝ) :
    |U P v k t| ≤ (n : ℝ)⁻¹ * n + ∑ a, |P.η.1 a * Degree.phi (P.η.2 a) k| := by
  rw [U_eq_gap]
  exact gap_bound P v k (fun b => by unfold threshold; split <;> norm_num)

theorem threshold_joint : Measurable (Function.uncurry threshold) := by
  exact Measurable.ite (measurableSet_le measurable_fst (Real.continuous_sqrt.measurable.comp
    measurable_snd)) measurable_const measurable_const

theorem U_joint (P : Population ℓ) (n k : ℕ) :
    Measurable (fun z : Vertex n ℓ × ℝ => U P z.1 k z.2) := by
  simp_rw [U_eq_gap, gap]
  refine Measurable.sub (Measurable.const_mul ?_ _)
    (Finset.measurable_fun_sum _ fun a _ => Measurable.const_mul ?_ _)
  · refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_eq_fun
        ((measurable_pi_apply i).comp (Empirical.meas_deg.comp measurable_fst)) measurable_const
    · exact threshold_joint.comp (show Measurable (fun z : Vertex n ℓ × ℝ => (z.2,z.1.2 i))
        by fun_prop)
  · exact ((threshold_joint.stronglyMeasurable.integral_prod_right
      (ν := P.b a)).measurable.comp measurable_snd)

theorem U_measurable (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) :
    Measurable (U P v k) := by
  have h := (U_joint P n k).comp (show Measurable (fun t : ℝ => (v,t)) by fun_prop)
  simp only [Function.comp_def] at h
  exact h

theorem U_integrable (P : Population ℓ) (v : Vertex n ℓ) (k : ℕ) :
    IntegrableOn (U P v k) (Set.Ioc (0:ℝ) (√2)) := by
  exact Integrable.of_bound (U_measurable P v k).aestronglyMeasurable _
    (ae_of_all _ fun t => by rw [Real.norm_eq_abs]; exact U_bound P v k t)

end GraphClustering.Pressure.Original
end
