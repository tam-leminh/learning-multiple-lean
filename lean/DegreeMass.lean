module

public import Degree
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FieldSimp

/-! The Poisson mixture and its first two moments in Appendices N and O. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R : ℝ} {η : Param ℓ}

/-- The ratio of the second rate moment to the mean degree in (30). -/
def cg (η : Param ℓ) : ℝ := (∑ i, η.1 i * η.2 i ^ 2) / mean η

theorem mean_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) : 0 < mean η := by
  exact Finset.sum_pos (fun i _ => mul_pos (hδ.trans_le (hη.weight i))
    (hδ.trans_le (hη.rate i))) Finset.univ_nonempty

theorem cg_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) : 0 < cg η := by
  apply div_pos _ (mean_pos hδ hη)
  exact Finset.sum_pos (fun i _ => mul_pos (hδ.trans_le (hη.weight i))
    (pow_pos (hδ.trans_le (hη.rate i)) 2)) Finset.univ_nonempty

theorem phi_pos {y : ℝ} (hy : 0 < y) (k : ℕ) : 0 < phi y k := by
  unfold phi
  positivity

theorem mass_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) :
    0 < mass η k :=
  Finset.sum_pos (fun i _ => mul_pos (hδ.trans_le (hη.weight i))
    (phi_pos (hδ.trans_le (hη.rate i)) k)) Finset.univ_nonempty

theorem sizeMass_nonneg [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) :
    0 ≤ sizeMass η k :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg k) (mass_pos hδ hη k).le) (mean_pos hδ hη).le

theorem sizeMass_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) {k : ℕ} (hk : 0 < k) :
    0 < sizeMass η k :=
  div_pos (mul_pos (Nat.cast_pos.mpr hk) (mass_pos hδ hη k)) (mean_pos hδ hη)

theorem posterior_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) (i : Fin ℓ) :
    0 < posterior η k i :=
  div_pos (mul_pos (hδ.trans_le (hη.weight i))
    (phi_pos (hδ.trans_le (hη.rate i)) k)) (mass_pos hδ hη k)

theorem posterior_sum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) :
    ∑ i, posterior η k i = 1 := by
  unfold posterior
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (mass_pos hδ hη k).ne'

/-- The exponential series normalizes the Poisson probabilities. -/
theorem phi_hasSum (y : ℝ) : HasSum (phi y) 1 := by
  have h := (NormedSpace.expSeries_div_hasSum_exp y).mul_left (Real.exp (-y))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  exact h.congr_fun fun k => mul_div_assoc _ _ _

private theorem phi_succ (y : ℝ) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * phi y (k + 1) = y * phi y k := by
  unfold phi
  rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem phi_first_hasSum (y : ℝ) : HasSum (fun k : ℕ => (k : ℝ) * phi y k) y := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have h := (phi_hasSum y).mul_left y
  rw [mul_one] at h
  exact h.congr_fun (phi_succ y)

theorem phi_second_hasSum (y : ℝ) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * phi y k) (y + y ^ 2) := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
  have h := ((phi_first_hasSum y).add (phi_hasSum y)).mul_left y
  rw [show y * (y + 1) = y + y ^ 2 by ring] at h
  refine h.congr_fun fun k => ?_
  rw [sq, mul_assoc, phi_succ, Nat.cast_succ]
  ring

theorem mass_hasSum (hη : InBox δ R η) : HasSum (mass η) 1 := by
  have h := hasSum_sum (s := Finset.univ) (fun i _ => (phi_hasSum (η.2 i)).mul_left (η.1 i))
  simp only [mul_one, hη.total] at h
  exact h

theorem mass_first_hasSum (η : Param ℓ) :
    HasSum (fun k : ℕ => (k : ℝ) * mass η k) (mean η) := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (phi_first_hasSum (η.2 i)).mul_left (η.1 i))
  refine h.congr_fun fun k => ?_
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

/-- The second moment E[K²] = D(1 + c_g) used in (48). -/
theorem mass_second_hasSum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) :
    HasSum (fun k : ℕ => (k : ℝ) ^ 2 * mass η k) (mean η * (1 + cg η)) := by
  have h := hasSum_sum (s := Finset.univ)
    (fun i _ => (phi_second_hasSum (η.2 i)).mul_left (η.1 i))
  have hs : mean η * (1 + cg η) = ∑ i, η.1 i * (η.2 i + η.2 i ^ 2) := by
    unfold cg
    rw [mul_add, mul_one, mul_div_cancel₀ _ (mean_pos hδ hη).ne']
    simp only [mean, mul_add, Finset.sum_add_distrib]
  rw [hs]
  refine h.congr_fun fun k => ?_
  unfold mass
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem sizeMass_hasSum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) :
    HasSum (sizeMass η) 1 := by
  have h := (mass_first_hasSum η).div_const (mean η)
  rw [div_self (mean_pos hδ hη).ne'] at h
  exact h

end GraphClustering.Degree
end
