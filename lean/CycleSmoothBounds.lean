module

public import CycleSmoothDeriv

/-!
Appendix P, Lean Lemma 22(iii). Derivative bounds with constants independent of
the number of coordinates. The argument covers repeated derivative indices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace GraphClustering.Cycle
noncomputable section
variable {ι : Type*} [Fintype ι]

private theorem integrable_coord_sq (i : ι) :
    Integrable (fun z : ι → ℝ => z i ^ 2) (smoothNoise ι) :=
  integrable_comp_eval (X := fun _ => ℝ) (μ := fun _ => gaussianReal 0 1)
    (i := i) (f := fun u => u ^ 2)
    (integrable_pow_of_mem_interior_integrableExpSet (X := fun u : ℝ => u) (by simp) 2)

private theorem integral_coord_sq (i : ι) :
    (∫ z, z i ^ 2 ∂smoothNoise ι) = 1 := by
  rw [smoothNoise, integral_comp_eval (X := fun _ => ℝ) (μ := fun _ => gaussianReal 0 1)
    (i := i) (f := fun u => u ^ 2) (by fun_prop)]
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

private theorem abs_smoothDensity_integral_le {η : ℝ} (hη : 0 < η) (x : ι → ℝ)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s) {g : (ι → ℝ) → ℝ} (hg : Measurable g)
    {B : (ι → ℝ) → ℝ} (hi : Integrable B (smoothNoise ι))
    (h : ∀ z, |g (x + η • z)| ≤ B z) :
    |∫ y in s, smoothDensity η x y * g y| ≤ ∫ z, B z ∂smoothNoise ι := by
  rw [smoothDensity_integral hη x hs hg, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le hi
  filter_upwards with z
  rw [Real.norm_eq_abs]
  by_cases hz : x + η • z ∈ s
  · rw [Set.indicator_of_mem hz]
    exact h z
  · rw [Set.indicator_of_notMem hz, abs_zero]
    exact (abs_nonneg _).trans (h z)

variable [DecidableEq ι]

theorem coordDeriv_smoothTest_bound {η : ℝ} (hη : 0 < η) {s : Set (ι → ℝ)}
    (hs : Bornology.IsBounded s) (hm : MeasurableSet s) (i : ι) (x : ι → ℝ) :
    |coordDeriv i (smoothTest η s) x| ≤ 1 / η := by
  rw [coordDeriv_smoothTest η hs]
  have hi : Integrable (fun z : ι → ℝ => (1 + z i ^ 2) / (2 * η)) (smoothNoise ι) :=
    ((integrable_const (1 : ℝ)).add (integrable_coord_sq i)).div_const _
  refine (abs_smoothDensity_integral_le hη x hm
    (g := fun y => (y i - x i) / η ^ 2) (by fun_prop) hi ?_).trans ?_
  · intro z
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left, abs_div,
      abs_mul, abs_of_pos hη, abs_of_pos (sq_pos_of_pos hη)]
    rw [show η * |z i| / η ^ 2 = |z i| / η by field_simp]
    rw [div_le_div_iff₀ hη (by positivity)]
    have h : 2 * |z i| ≤ 1 + z i ^ 2 := by
      nlinarith [sq_nonneg (|z i| - 1), sq_abs (z i)]
    nlinarith [mul_le_mul_of_nonneg_right h hη.le]
  · rw [integral_div, integral_add (integrable_const _) (integrable_coord_sq i),
      integral_coord_sq, integral_const]
    simp
    field_simp
    norm_num

private theorem mixed_abs_bound (a b d : ℝ) (hd : |d| ≤ 1) :
    |a * b - d| ≤ (a ^ 2 + b ^ 2 + 2) / 2 := by
  apply (abs_sub _ _).trans
  rw [abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

/-- The same second derivative bound holds on and off the diagonal. -/
theorem coordDeriv_twice_smoothTest_bound {η : ℝ} (hη : 0 < η) {s : Set (ι → ℝ)}
    (hs : Bornology.IsBounded s) (hm : MeasurableSet s) (i j : ι) (x : ι → ℝ) :
    |coordDeriv j (coordDeriv i (smoothTest η s)) x| ≤ 2 / η ^ 2 := by
  rw [coordDeriv_twice_smoothTest η hs]
  have hsumsq : Integrable (fun z : ι → ℝ => z i ^ 2 + z j ^ 2) (smoothNoise ι) :=
    (integrable_coord_sq i).add (integrable_coord_sq j)
  have hi : Integrable (fun z : ι → ℝ => (z i ^ 2 + z j ^ 2 + 2) / 2 / η ^ 2)
      (smoothNoise ι) :=
    ((hsumsq.add (integrable_const (2 : ℝ))).div_const 2).div_const _
  refine (abs_smoothDensity_integral_le hη x hm
    (g := fun y => ((y i - x i) / η ^ 2) * ((y j - x j) / η ^ 2) -
      (if i = j then 1 else 0) / η ^ 2) (by fun_prop) hi ?_).trans ?_
  · intro z
    let d : ℝ := if i = j then 1 else 0
    have hd : |d| ≤ 1 := by unfold d; split <;> norm_num
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
    rw [show η * z i / η ^ 2 * (η * z j / η ^ 2) - d / η ^ 2 =
      (z i * z j - d) / η ^ 2 by field_simp]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hη)]
    exact div_le_div_of_nonneg_right (mixed_abs_bound _ _ _ hd) (sq_nonneg _)
  · rw [integral_div, integral_div, integral_add hsumsq (integrable_const _),
      integral_add (integrable_coord_sq i) (integrable_coord_sq j),
      integral_coord_sq, integral_coord_sq, integral_const]
    norm_num

end
end GraphClustering.Cycle
