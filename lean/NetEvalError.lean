module

public import NetEvalMoment

/-! Uniform arithmetic approximation to the profile energy in (48).
The branch denominator is evaluated without truncation and stays
above 1−B on the full enlarged box. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

variable [NeZero ℓ]

omit [NeZero ℓ] in
theorem denom_pos (he : Admissible η τ B e) (hB : B < 1) :
    0 < 1 - cg η * e.2.2 ^ 2 :=
  sub_pos.mpr (he.subcritical.trans_lt hB)

private theorem factor_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (hτ : τ < 1) (hB : B < 1) :
    0 ≤ mean η * e.2.2^2 / (1 - cg η * e.2.2^2) ∧
    mean η * e.2.2^2 / (1 - cg η * e.2.2^2) ≤ R / (1-B) := by
  have hm := mean_pos hδ hη
  have hR : mean η ≤ R := by
    calc
      mean η ≤ ∑ i, η.1 i * R :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hη.rate_le i)
          (hδ.le.trans (hη.weight i))
      _ = R := by rw [← sum_mul, hη.total, one_mul]
  have ht := pow_le_pow_left₀ (abs_nonneg e.2.2) (he.abs_le.trans hτ.le) 2
  rw [sq_abs,one_pow] at ht
  exact ⟨div_nonneg (mul_nonneg hm.le (sq_nonneg _)) (denom_pos he hB).le,
    div_le_div₀ (hm.le.trans hR) ((mul_le_of_le_one_right hm.le ht).trans hR)
      (sub_pos.mpr hB) (sub_le_sub_left he.subcritical _)⟩

def accuracy (R B : ℝ) := (3*R^2 + 1) * (16 + 32 * (R / (1-B)))

/-- For any fixed precision J the total error is O(n^(-J)), uniformly in
the degree law, both moment vectors and the interaction parameter. -/
theorem energy_error (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) (hJ : 0 < J) :
    ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (e : Triple ℓ), InBox δ R η →
      Admissible η τ B e →
      |energy n J η e - rawProduct η e e| ≤ accuracy R B / (n:ℝ)^J := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop R), Path.degree_truncation ℓ hδ R J] with n hn hR ht
  intro η e hη he
  obtain ⟨_,hv',hr'⟩ := ht η hη 0 (by norm_num)
  have hv := (vertex_bounds hδ hη he hn hR hJ hv').2.2
  obtain ⟨hp,hu,hr⟩ := endpoint_bounds hδ hη he hn hR hJ hr'
  obtain ⟨_,hp',hu'⟩ := endpointProduct_bounds hδ hη he he
  obtain ⟨hf,hf'⟩ := factor_bounds hδ hη he hτ hB
  have hs := (square_error hp hu hp' hu').trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))
  let c := mean η * e.2.2^2 / (1 - cg η * e.2.2^2)
  have heq : energy n J η e - rawProduct η e e =
      (vertex n J η e.1 - vertexProduct η e e) +
      c * (endpoint n J η e.2.1 ^2 - endpointProduct η e e ^2) := by
    unfold energy rawProduct c
    ring
  rw [heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hf]
  refine (add_le_add hv (mul_le_mul hf' hs (abs_nonneg _) (hf.trans hf'))).trans_eq ?_
  unfold accuracy err
  ring

/-- Requested n⁻¹ tolerance, using precision four throughout. -/
theorem approx_error (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (e : Triple ℓ), InBox δ R η →
      Admissible η τ B e → |approx n η e - rawProduct η e e| ≤ 1 / (n:ℝ) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (accuracy R B)), energy_error ℓ hδ R hτ hB (show 0 < 4 by decide)]
    with n hn hc h
  intro η e hη he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h3 := hc.trans (le_self_pow₀ hn' (by decide : (3:ℕ) ≠ 0))
  refine (h η e hη he).trans ((div_le_div_of_nonneg_right h3 (by positivity)).trans_eq ?_)
  field_simp

end GraphClustering.NetEval
end
