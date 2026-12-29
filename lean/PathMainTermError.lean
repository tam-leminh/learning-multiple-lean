module

public import PathMainTermLabels

/-! Convert a pointwise endpoint comparison on labelled paths into
the summable error used in Step 5 of the proof of Lemma 18. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Finset GraphClustering.Degree
namespace GraphClustering.Path

variable {ℓ n j L : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R H B C : ℝ} {e f : Candidate}

/-- Size bias can only increase the mean of the propensities. -/
theorem mean_le_cg (hδ : 0 < δ) (hη : InBox δ R η) : mean η ≤ cg η := by
  apply (le_div_iff₀ (mean_pos hδ hη)).mpr
  have hv : 0 ≤ ∑ i, η.1 i * (η.2 i - mean η)^2 :=
    sum_nonneg fun i _ => mul_nonneg (hδ.le.trans (hη.weight i)) (sq_nonneg _)
  have heq (i : Fin ℓ) : η.1 i * (η.2 i - mean η)^2 =
      η.1 i * η.2 i ^ 2 - η.1 i * η.2 i * (2 * mean η) + η.1 i * (mean η)^2 := by ring
  simp only [heq, sum_add_distrib, sum_sub_distrib, ← sum_mul, hη.total] at hv
  unfold mean at *
  linarith

theorem labelPathWeight_nonneg (hδ : 0 < δ) (hη : InBox δ R η)
    (j : ℕ) (x : Fin (j+2) → Fin ℓ) : 0 ≤ labelPathWeight η j x :=
  mul_nonneg (prod_nonneg fun _ _ => hδ.le.trans (hη.weight _))
    (prod_nonneg fun _ _ => div_nonneg (mul_nonneg (hδ.le.trans (hη.rate _))
      (hδ.le.trans (hη.rate _))) (mean_pos hδ hη).le)

/-- No prefactor is needed in the geometric bound for the sum of the
absolute weights, including for length one. -/
theorem label_weight_control (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (j : ℕ) :
    (∑ x : Fin (j+2) → Fin ℓ, |labelPathWeight η j x * (e.t * f.t)^(j+1)|) ≤ B^(j+1) := by
  have hm := mean_pos hδ hη
  have hc := (cg_pos hδ hη).le
  have hr : |cg η * (e.t * f.t)| ≤ B := by
    rw [abs_le]
    constructor
    · linarith only [he.subcritical, hf.subcritical, mul_nonneg hc (sq_nonneg (e.t + f.t))]
    · linarith only [he.subcritical, hf.subcritical, mul_nonneg hc (sq_nonneg (e.t - f.t))]
  have hs := labelPathWeight_average hδ hη j (fun _ => 1)
  simp only [mul_one, ← mul_div_assoc, ← sum_div, show (∑ i, η.1 i * η.2 i) = mean η from rfl,
    div_self hm.ne', one_pow] at hs
  simp only [abs_mul, abs_of_nonneg (labelPathWeight_nonneg hδ hη _ _), ← sum_mul, hs, abs_pow]
  refine le_trans ?_ (pow_le_pow_left₀ (abs_nonneg _) hr (j+1))
  rw [abs_mul, abs_of_nonneg hc, abs_mul, mul_pow (cg η), pow_succ (cg η),
    mul_comm (cg η ^ j)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mean_le_cg hδ hη) (pow_nonneg hc _)) (by positivity)

/-- A general joint endpoint factor can incorporate dependence of the
external degrees and corrections for the edges on the path. -/
def labelledTerm (η : Param ℓ) (e f : Candidate) (n j : ℕ)
    (F : (Fin (j+2) → Fin ℓ) → ℝ) : ℝ :=
  embeddingFraction n (j+2) *
    ∑ x, labelPathWeight η j x * (e.t * f.t)^(j+1) * F x

def poissonFactor (η : Param ℓ) (e f : Candidate) (j : ℕ) (x : Fin (j+2) → Fin ℓ) : ℝ :=
  endpointPoisson η e f (x 0) * endpointPoisson η e f (x (Fin.last (j+1)))

theorem labelledTerm_error (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f)
    (hn : 0 < n) (hC : 0 ≤ C) {F : (Fin (j+2) → Fin ℓ) → ℝ}
    (hF : ∀ x, |F x - poissonFactor η e f j x| ≤ C * ((j:ℝ)+2) / n) :
    |labelledTerm η e f n j F - embeddingFraction n (j+2) * pathTerm η e f j| ≤
      C * ((j:ℝ)+2) * B^(j+1) / n := by
  have hs : pathTerm η e f j =
      ∑ x, labelPathWeight η j x * (e.t * f.t)^(j+1) * poissonFactor η e f j x := by
    rw [← labelMainTerm_sum hδ hη he hf]
    exact sum_congr rfl fun x _ => by unfold labelMainTerm poissonFactor; ring
  have hh := embeddingFraction_mem hn (j+2)
  rw [labelledTerm, hs, ← mul_sub, abs_mul, abs_of_nonneg hh.1, ← sum_sub_distrib]
  refine (mul_le_of_le_one_left (abs_nonneg _) hh.2).trans ?_
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, |labelPathWeight η j x * (e.t * f.t)^(j+1)| * (C * ((j:ℝ)+2) / n) :=
      sum_le_sum fun x _ => by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)
    _ ≤ B^(j+1) * (C * ((j:ℝ)+2) / n) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (label_weight_control hδ hη he hf j) (by positivity)
    _ = _ := by ring

theorem labelledTerm_approx (hδ : 0 < δ) (hη : InBox δ R η)
    (hB₀ : 0 ≤ B) (hB : B < 1) (he : MainControlled η H B e)
    (hf : MainControlled η H B f) (hn : 0 < n) (hcut : (n:ℝ)*B^(3*L) ≤ 1)
    (hC : 0 ≤ C) {D : ℝ} {F : (j : ℕ) → (Fin (j+2) → Fin ℓ) → ℝ}
    (hD : |D - diagonalTerm η e f| ≤ C/n)
    (hF : ∀ j ∈ range L, ∀ x, |F j x - poissonFactor η e f j x| ≤ C * ((j:ℝ)+2) / n) :
    |D + (∑ j ∈ range L, labelledTerm η e f n j (F j)) - ⟪vector η e, vector η f⟫| ≤
      mainConstant R H B C * scale n :=
  mainTerm_approx hδ hη hB₀ hB he hf hn hcut hC hD
    (fun j hj => labelledTerm_error hδ hη he hf hn hC (hF j hj))

end GraphClustering.Path
end

