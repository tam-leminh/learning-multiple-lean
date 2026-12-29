module

public import DegreeLaw
public import PathSwapDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Appendix N, equation (39). Uniform logarithmic errors for a product
of non-edge factors with sparse Bernoulli parameters. -/

@[expose] public section
noncomputable section
open Finset Real
namespace GraphClustering.Path
open Degree

variable {ℓ n : ℕ} {η : Param ℓ} {δ R τ K C : ℝ}


private theorem log_nonedge {p : ℝ} (hp' : p ≤ 1/2) :
    |log (1-p) + p| ≤ 2 * p^2 := by
  have h : 0 < 1 - p := by linarith
  have h1 := Real.log_le_sub_one_of_pos h
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at h2
  have h3 : (1 - p)⁻¹ ≤ 1 + p + 2 * p^2 := by
    rw [inv_le_iff_one_le_mul₀ h]
    linarith only [mul_nonneg (sq_nonneg p) (show 0 ≤ 1 - 2*p by linarith)]
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg p]⟩

private theorem log_edge_error {p c : ℝ} (hp : 0 ≤ p) (hc : p ≤ c) (hc' : c ≤ 1/2)
    (b : Bool) :
    |log (if b then 1 else 1-p) + p| ≤ 2 * c^2 + c * (if b then 1 else 0) := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, mul_zero, add_zero]
    exact (log_nonedge (hc.trans hc')).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hc 2) (by norm_num))
  · simp only [ite_true, log_one, zero_add, abs_of_nonneg hp, mul_one]
    linarith [sq_nonneg c]


private theorem log_product_error (hn : 0 < (n:ℝ)) (hC : 0 ≤ C) (hc : C/n ≤ 1/2)
    (p : Edge n → ℝ) (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) (C/n))
    (g : Graph n) (hg : (∑ e, if g e then (1:ℝ) else 0) ≤ K * n) :
    |log (∏ e, if g e then 1 else 1-p e) + ∑ e, p e| ≤ 2*C^2 + K*C := by
  have hpos (e : Edge n) : 0 < (if g e then 1 else 1-p e) := by
    split
    · exact zero_lt_one
    · linarith only [(hp e).2.trans hc]
  rw [Real.log_prod (fun e _ => (hpos e).ne'), ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ e, (2 * (C/n)^2 + C/n * (if g e then 1 else 0)) :=
      sum_le_sum fun e _ => log_edge_error (hp e).1 (hp e).2 hc _
    _ ≤ (n:ℝ) * n * (2 * (C/n)^2) + C/n * (K*n) := by
      simp only [sum_add_distrib, sum_const, card_univ, Edge, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, ← mul_sum]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hg (by positivity))
    _ = _ := by field_simp

private theorem mean_bounds (hδ : 0 < δ) (hη : InBox δ R η) : δ ≤ mean η ∧ mean η ≤ R := by
  constructor
  · calc
      _ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  · calc
      _ ≤ ∑ i, η.1 i * R := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate_le i) (hδ.le.trans (hη.weight i))
      _ = _ := by rw [← sum_mul, hη.total, one_mul]


def propensitySum (η : Param ℓ) (x : Fin n → Label ℓ) : ℝ :=
  ∑ i, η.2 (x i).1 / mean η

def signedSum (η : Param ℓ) (x : Fin n → Label ℓ) : ℝ :=
  ∑ i, (if (x i).2 then (1:ℝ) else -1) * (η.2 (x i).1 / mean η)

private def diagRate (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (i : Fin n) : ℝ :=
  η.2 (x i).1 ^ 2 * (1 + τ) / (mean η * n)

private theorem diag_bound (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < (n:ℝ)) (x : Fin n → Label ℓ) :
    |∑ i, diagRate η τ x i| ≤ 2 * R^2 / δ := by
  have hd := (mean_bounds hδ hη).1
  have hm := hδ.trans_le hd
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin n, 2 * R^2 / δ / n := by
      apply sum_le_sum
      intro i _
      have hz : 0 ≤ 1 + τ := by linarith
      have hsq := pow_le_pow_left₀ (hδ.le.trans (hη.rate (x i).1)) (hη.rate_le _) 2
      rw [diagRate, abs_of_nonneg (by positivity), ← div_div]
      apply div_le_div_of_nonneg_right _ hn.le
      apply (div_le_div_of_nonneg_right _ hm.le).trans
        (div_le_div_of_nonneg_left (by positivity) hδ hd)
      rw [mul_comm (2:ℝ)]
      exact mul_le_mul hsq (by linarith) hz (sq_nonneg _)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']


private theorem all_pairs (hd : 0 < mean η) (hn : 0 < (n:ℝ)) (τ : ℝ)
    (x : Fin n → Label ℓ) :
    2 * (∑ e, edgeRate η τ x e) + (∑ i, diagRate η τ x i) =
    mean η / n * (propensitySum η x)^2 + (mean η * τ / n) * (signedSum η x)^2 := by
  let s (i : Fin n) := η.2 (x i).1 / mean η
  let t (i : Fin n) := (if (x i).2 then (1:ℝ) else -1) * s i
  let p (i j : Fin n) := edgeRate η τ x (i,j)
  have hp : 2 * (∑ e, edgeRate η τ x e) = ∑ i, ∑ j, (p i j + p j i) := by
    rw [Fintype.sum_prod_type, two_mul]
    simp only [sum_add_distrib]
    congr 1
    exact sum_comm
  have he (i j : Fin n) :
      p i j + p j i + (if j = i then diagRate η τ x i else 0) =
        mean η / n * s i * s j + mean η * τ / n * t i * t j := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · cases hi : (x i).2 <;> cases hj : (x j).2 <;>
        simp [p, edgeRate, hij, hij.ne', hij.not_gt, s, t, hi, hj] <;> field_simp <;> ring
    · cases hi : (x i).2 <;> simp [p, edgeRate, diagRate, s, t, hi] <;> field_simp
    · cases hi : (x i).2 <;> cases hj : (x j).2 <;>
        simp [p, edgeRate, hji, hji.ne, hji.not_gt, s, t, hi, hj] <;> field_simp <;> ring
  calc
    _ = ∑ i, ∑ j, (p i j + p j i + (if j = i then diagRate η τ x i else 0)) := by
      rw [hp]
      simp only [sum_add_distrib, Fintype.sum_ite_eq']
    _ = ∑ i, ∑ j, (mean η / n * s i * s j + mean η * τ / n * t i * t j) :=
      sum_congr rfl fun i _ => sum_congr rfl fun j _ => he i j
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum, ← sum_mul, mul_assoc, sq]
      rfl


/-- Cost of the quadratic log error, the omitted edges and half the diagonal. -/
def swapError (δ R K : ℝ) : ℝ :=
  let C := 2 * R^2 / δ
  2*C^2 + K*C + C/2

/-- Equation (39) with a uniform, explicit remainder for graphs with at
most K n edges. The bound includes both signs of the interaction τ. -/
theorem swapFactor_log (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hc : 2*(2*R^2/δ) ≤ n) (x : Fin n → Label ℓ)
    (g : Graph n) (hg : (∑ e, if g e then (1:ℝ) else 0) ≤ K * n) :
    |log (swapFactor η τ x g) - (mean η*n/2 -
       mean η/(2*n) * (propensitySum η x - n)^2 -
       mean η*τ/(2*n) * (signedSum η x)^2)| ≤ swapError δ R K := by
  let C := 2*R^2/δ
  have hC : 0 ≤ C := by unfold C; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc' : C/n ≤ 1/2 := (div_le_iff₀ hn').mpr (by unfold C; linarith)
  have hp := rate_bounds hδ hη ht x
  have ht' := log_product_error hn' hC hc' _ hp g hg
  have hd := hδ.trans_le (mean_bounds hδ hη).1
  have he := all_pairs hd hn' τ x
  have hdiag := diag_bound hδ hη ht hn' x
  have hpos : 0 < ∏ e, if g e then (1:ℝ) else 1 - edgeRate η τ x e := by
    apply prod_pos
    intro e _
    split
    · exact zero_lt_one
    · linarith only [(hp e).2.trans hc']
  have hs : (∑ i, η.2 (x i).1) = mean η * propensitySum η x := by
    rw [propensitySum, mul_sum]
    exact sum_congr rfl fun _ _ => (mul_div_cancel₀ _ hd.ne').symm
  rw [swapFactor, Real.log_mul (exp_pos _).ne' hpos.ne', Real.log_exp, hs]
  have hmain : mean η*n/2 - mean η/(2*n) * (propensitySum η x - n)^2 -
       mean η*τ/(2*n) * (signedSum η x)^2 =
       mean η * propensitySum η x - (∑ e, edgeRate η τ x e) -
       (∑ i, diagRate η τ x i) / 2 := by
    rw [show (mean η * propensitySum η x - (∑ e, edgeRate η τ x e) -
       (∑ i, diagRate η τ x i) / 2) = mean η * propensitySum η x -
       (2 * (∑ e, edgeRate η τ x e) + (∑ i, diagRate η τ x i))/2 by ring, he]
    field_simp
    ring
  rw [hmain]
  change _ ≤ 2*C^2 + K*C + C/2
  change _ ≤ C at hdiag
  obtain ⟨h1,h2⟩ := abs_le.mp ht'
  obtain ⟨h3,h4⟩ := abs_le.mp hdiag
  exact abs_le.mpr ⟨by linarith only [h1,h3], by linarith only [h2,h4]⟩


variable {B : ℝ}

/-- The event controlling both signed and unsigned propensity sums. -/
def SquareControl (η : Param ℓ) (x : Fin n → Label ℓ) (B : ℝ) : Prop :=
  (propensitySum η x - n)^2 ≤ B * n * log n ∧
  (signedSum η x)^2 ≤ B * n * log n

private theorem centered_log (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hc : 2*(2*R^2/δ) ≤ n) (x : Fin n → Label ℓ)
    (g : Graph n) (hg : (∑ e, if g e then (1:ℝ) else 0) ≤ K * n)
    (hx : SquareControl η x B) :
    |log (swapFactor η τ x g) - mean η*n/2| ≤ swapError δ R K + R*B*log n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hD := mean_bounds hδ hη
  have hd := hδ.trans_le hD.1
  have hR := hd.trans_le hD.2
  have h₁ := swapFactor_log hδ hη ht hn hc x g hg
  have aux {t : ℝ} (h : t^2 ≤ B * n * log n) :
      mean η / (2*n) * t^2 ≤ R * B * log n / 2 := by
    calc
      _ ≤ R / (2*n) * (B * n * log n) :=
        mul_le_mul (div_le_div_of_nonneg_right hD.2 (by positivity)) h (sq_nonneg t) (by positivity)
      _ = _ := by field_simp
  have hu := aux hx.1
  have hv : |mean η*τ/(2*n) * (signedSum η x)^2| ≤ R * B * log n / 2 := by
    rw [show mean η*τ/(2*n) * (signedSum η x)^2 =
        τ * (mean η/(2*n) * (signedSum η x)^2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ mean η/(2*n) * (signedSum η x)^2)]
    exact (mul_le_of_le_one_left (by positivity) ht).trans (aux hx.2)
  have h0 : 0 ≤ mean η / (2*n) * (propensitySum η x - n)^2 := by positivity
  obtain ⟨h₂,h₃⟩ := abs_le.mp h₁
  obtain ⟨h₄,h₅⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith only [h₂,hu,h₅], by linarith only [h₃,h₄,h0,hu]⟩


/-- The exponent is independent of n, of the observed graph and of both
label vectors. The latter can be the original and auxiliary labels. -/
def swapExponent (δ R K B : ℝ) : ℝ := 2 * (swapError δ R K / log 2 + R*B)

theorem swapFactor_ratio (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 ≤ n) (hc : 2*(2*R^2/δ) ≤ n) (x y : Fin n → Label ℓ)
    (g : Graph n) (hg : (∑ e, if g e then (1:ℝ) else 0) ≤ K * n)
    (hx : SquareControl η x B) (hy : SquareControl η y B) :
    swapFactor η τ x g / swapFactor η τ y g ≤ (n:ℝ) ^ swapExponent δ R K B := by
  have hn0 : 0 < n := by omega
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hc' : 2*R^2/δ/n ≤ 1/2 := (div_le_iff₀ hn').mpr (by linarith)
  have hpos (z : Fin n → Label ℓ) : 0 < swapFactor η τ z g :=
    swapFactor_pos η τ z g fun e => ((rate_bounds hδ hη ht z e).2.trans hc').trans_lt (by norm_num)
  have hK : 0 ≤ K := by
    apply le_of_mul_le_mul_right _ hn'
    rw [zero_mul]
    exact (sum_nonneg fun e _ => by split <;> norm_num).trans hg
  have hE : 0 ≤ swapError δ R K := by unfold swapError; dsimp only; positivity
  have hx' := (abs_le.mp (centered_log hδ hη ht hn0 hc x g hg hx)).2
  have hy' := (abs_le.mp (centered_log hδ hη ht hn0 hc y g hg hy)).1
  have hl := log_le_log (by norm_num : (0:ℝ) < 2) (show (2:ℝ) ≤ n by exact_mod_cast hn)
  have h2 := log_pos (by norm_num : (1:ℝ) < 2)
  have hcost := mul_le_mul_of_nonneg_right hl
    (div_nonneg hE h2.le)
  rw [mul_div_cancel₀ _ h2.ne'] at hcost
  rw [Real.rpow_def_of_pos hn', ← Real.log_le_iff_le_exp (div_pos (hpos x) (hpos y)),
      Real.log_div (hpos x).ne' (hpos y).ne', swapExponent]
  linarith only [hx',hy',hcost]

end GraphClustering.Path
end
