module

public import NetEvalDefs
public import Mathlib.Tactic.FieldSimp

/-! One-sided relative bounds for the exponential and all mixture weights.
For z = y / n^J, compare 1−z with exp(−z) and (1−z²) exp(−z), then
use Bernoulli's inequality on the lower bound. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

def err (n J : ℕ) (R : ℝ) : ℝ := R^2 / (n:ℝ)^J

theorem err_nonneg (n J : ℕ) (R : ℝ) : 0 ≤ err n J R := by
  unfold err
  positivity

/-- The computed value a underestimates b by at most ε times b. -/
structure Within (ε a b : ℝ) : Prop where
  lower : (1 - ε) * b ≤ a
  upper : a ≤ b

namespace Within

variable {ε a b c : ℝ}

theorem scale (h : Within ε a b) (hc : 0 ≤ c) : Within ε (c*a) (c*b) := by
  refine ⟨?_,mul_le_mul_of_nonneg_left h.upper hc⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h.lower hc

theorem mul (h : Within ε a b) (hc : 0 ≤ c) : Within ε (a*c) (b*c) := by
  simpa only [mul_comm c] using h.scale hc

theorem div (h : Within ε a b) (hc : 0 ≤ c) : Within ε (a/c) (b/c) := by
  simpa only [div_eq_mul_inv] using h.mul (inv_nonneg.mpr hc)

theorem sum {ι : Type*} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, Within ε (f i) (g i)) :
    Within ε (∑ i, f i) (∑ i, g i) := by
  refine ⟨?_,sum_le_sum fun i _ => (h i).upper⟩
  rw [mul_sum]
  exact sum_le_sum fun i _ => (h i).lower

theorem abs_sub (h : Within ε a b) : |a-b| ≤ ε*b := by
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.upper)]
  linarith only [h.lower]

end Within

private theorem exp_bounds {y : ℝ} {d : ℕ} (hy : 0 < y) (hyR : y ≤ R)
    (hd : R < (d:ℝ)) :
    0 < (1-y/d)^d ∧ Within (R^2 / d) ((1-y/d)^d) (Real.exp (-y)) := by
  let z := y / d
  have hd0 := hy.trans_le hyR |>.trans hd
  have hz : 0 ≤ z := div_nonneg hy.le hd0.le
  have hz' : z < 1 := (div_lt_one hd0).mpr (hyR.trans_lt hd)
  have hz2 : z^2 ≤ 1 := pow_le_one₀ hz hz'.le
  have hup : 1-z ≤ Real.exp (-z) := by linarith only [Real.add_one_le_exp (-z)]
  have hlo : (1-z^2)*Real.exp (-z) ≤ 1-z := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp z) (sub_nonneg.mpr hz'.le))
  have he : Real.exp (-y) = Real.exp (-z)^d := by
    rw [← Real.exp_natCast_mul, mul_neg, mul_div_cancel₀ _ hd0.ne']
  have hbr : 1 - R^2/d ≤ (1-z^2)^d := by
    calc
      _ ≤ 1 - y^2/d := sub_le_sub_left (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hy.le hyR 2) hd0.le) _
      _ = 1 + (d:ℝ) * (-(z^2)) := by unfold z; field_simp; ring
      _ ≤ (1 + -(z^2))^d := one_add_mul_le_pow (by linarith only [hz2]) d
  refine ⟨pow_pos (sub_pos.mpr hz') d, ?_, ?_⟩
  · rw [he]
    refine (mul_le_mul_of_nonneg_right hbr (by positivity :
      0 ≤ Real.exp (-z)^d)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hz2) (Real.exp_pos _).le) hlo d
  · rw [he]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hz'.le) hup d

theorem expApprox_bounds (hn : R < (n:ℝ)) (hJ : 0 < J) {y : ℝ}
    (hy : 0 < y) (hyR : y ≤ R) :
    0 < expApprox n J y ∧ Within (err n J R) (expApprox n J y) (Real.exp (-y)) := by
  have hd := hn.trans_le (Nat.cast_le.mpr (Nat.le_self_pow hJ.ne' n))
  rw [err, ← Nat.cast_pow]
  exact exp_bounds hy hyR hd

theorem approxPhi_bounds (hn : R < (n:ℝ)) (hJ : 0 < J) {y : ℝ}
    (hy : 0 < y) (hyR : y ≤ R) (k : ℕ) :
    0 < approxPhi n J y k ∧ Within (err n J R) (approxPhi n J y k) (phi y k) := by
  obtain ⟨hp,he⟩ := expApprox_bounds hn hJ hy hyR
  unfold approxPhi phi
  exact ⟨by positivity, (he.mul (pow_nonneg hy.le k)).div (Nat.cast_nonneg k.factorial)⟩

variable [NeZero ℓ]

theorem approxMass_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (k : ℕ) :
    0 < approxMass n J η k ∧ Within (err n J R) (approxMass n J η k) (mass η k) := by
  have h (i : Fin ℓ) := approxPhi_bounds hn hJ (hδ.trans_le (hη.rate i)) (hη.rate_le i) k
  exact ⟨sum_pos (fun i _ => mul_pos (hδ.trans_le (hη.weight i)) (h i).1) univ_nonempty,
    Within.sum fun i => (h i).2.scale (hδ.le.trans (hη.weight i))⟩

theorem approxSizeMass_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (k : ℕ) :
    0 ≤ approxSizeMass n J η k ∧
    Within (err n J R) (approxSizeMass n J η k) (sizeMass η k) := by
  obtain ⟨hp,he⟩ := approxMass_bounds hδ hη hn hJ k
  have hm := (mean_pos hδ hη).le
  exact ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.le) hm,
    (he.scale (Nat.cast_nonneg k)).div hm⟩

end GraphClustering.NetEval
end
