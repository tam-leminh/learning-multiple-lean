module

public import PathExpansionEdges
public import PathSwapHoeffding

/-! Appendix N, Step 1. Concentration of the two original propensity sums. -/

@[expose] public section
noncomputable section
open Finset Real Filter
open scoped Topology
namespace GraphClustering.Path
open Degree

variable {ℓ n : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R τ M A : ℝ}

private theorem one_sum_tail (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n)
    (hM : 0 < M) (hA : 0 < A) (ht : Real.sqrt (16*M*log n / n) ≤ 1)
    (F : Label ℓ → ℝ) (hF : ∀ u, |F u| ≤ A) (m : ℝ)
    (hm : ∑ u, labelWeight η u * F u = m) :
    (∑ x : Fin n → Label ℓ, (∏ i, labelWeight η (x i)) *
      (if ((∑ i, F (x i)) - n*m)^2 ≤ (A^2 * (16*M)) * n * log n
       then (0:ℝ) else 1)) ≤ 2 * (n:ℝ)^(-M) := by
  let t := Real.sqrt (16*M*log n / n)
  let f := fun (_ : Fin n) u => F u / A
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have h0 : 0 ≤ t := sqrt_nonneg _
  have h2 : t^2 = 16*M*log n / n := Real.sq_sqrt (by positivity)
  have hw (u : Label ℓ) : 0 ≤ labelWeight η u := (half_pos (hδ.trans_le (hη.weight u.1))).le
  have hf (i : Fin n) (u : Label ℓ) : |f i u| ≤ 1 := by
    unfold f
    rw [abs_div, abs_of_pos hA]
    exact (div_le_one hA).mpr (hF u)
  have h := coordinate_tail (w := fun _ : Fin n => labelWeight η) (f := f)
    (fun _ => hw) (fun _ => label_total hη) hf hn h0 ht
  refine le_trans ?_ (h.trans_eq ?_)
  · apply sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun _ _ => hw _)
    have he : (∑ i, f i (x i)) / n - (∑ i, ∑ y, labelWeight η y * f i y) / n =
        ((∑ i, F (x i)) - n*m) / (n*A) := by
      simp only [f, div_eq_mul_inv, ← mul_assoc, ← sum_mul, hm, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [he]
    split
    · split <;> norm_num
    next hbad =>
      rw [ite_eq_left]
      apply lt_of_not_ge
      intro hh
      apply hbad
      rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)*A), div_le_iff₀ (by positivity)] at hh
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq ?_
      rw [mul_pow, h2]
      field_simp
  · rw [h2, Real.rpow_def_of_pos hn']
    congr 2
    field_simp


private theorem original_control_fixed (hδ : 0 < δ) (hR : δ ≤ R) (hη : InBox δ R η)
    (τ : ℝ) (hn : 0 < n) (hM : 0 < M) (ht : Real.sqrt (16*M*log n / n) ≤ 1) :
    Expect (jointMass (n:=n) η τ)
      (fun x _ _ => if SquareControl η x ((R/δ)^2*(16*M)) then 0 else 1) ≤
      4 * (n:ℝ)^(-M) := by
  let s := fun u : Label ℓ => η.2 u.1 / mean η
  let z := fun u : Label ℓ => (if u.2 then (1:ℝ) else -1) * s u
  have hA : 0 < R/δ := div_pos (hδ.trans_le hR) hδ
  have hd : δ ≤ mean η := by
    calc
      _ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hm := hδ.trans_le hd
  have hs (u : Label ℓ) : |s u| ≤ R/δ := by
    have hi := hδ.trans_le (hη.rate u.1)
    unfold s
    rw [abs_of_pos (by positivity)]
    exact (div_le_div_of_nonneg_right (hη.rate_le _) hm.le).trans
      (div_le_div_of_nonneg_left (hδ.trans_le hR).le hδ hd)
  have hz (u : Label ℓ) : |z u| ≤ R/δ := by
    cases h : u.2 <;> simpa [z, h] using hs u
  have hes : ∑ u, labelWeight η u * s u = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, labelWeight, s, ← add_mul, add_halves]
    simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  have hez : ∑ u, labelWeight η u * z u = 0 := by
    rw [Fintype.sum_prod_type]
    simp [labelWeight, z, s]
  have ha := one_sum_tail hδ hη hn hM hA ht s hs 1 hes
  have hb := one_sum_tail hδ hη hn hM hA ht z hz 0 hez
  rw [Expect_joint hδ hη τ, jointAvg]
  have he (x : Fin n → Label ℓ) :
      (∑ g : Graph n, ∏ e, coin (edgeRate η τ x e) (g e)) = 1 :=
    product_total (w := fun e => coin (edgeRate η τ x e)) (fun _ => coin_total _)
  simp only [edgeAvg, ← sum_mul, he, one_mul]
  apply le_trans _ ((add_le_add ha hb).trans_eq (by ring))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun i _ =>
    (half_pos (hδ.trans_le (hη.weight (x i).1))).le)
  simp only [SquareControl, propensitySum, signedSum, s, z, mul_one, mul_zero, sub_zero]
  split_ifs <;> grind


/-- Both propensity sums concentrate under the original probability. -/
theorem original_control (hδ : 0 < δ) (hR : δ ≤ R) :
    ∀ M : ℝ, 0 < M → ∃ B : ℝ, 0 < B ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 → Expect (jointMass (n:=n) η τ)
        (fun x _ _ => if SquareControl η x B then 0 else 1) ≤ 4 * (n:ℝ)^(-M) := by
  intro M hM
  have hRp := hδ.trans_le hR
  refine ⟨(R/δ)^2*(16*M), by positivity, ?_⟩
  have ht : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 (0:ℝ)) := by
    simpa only [Function.comp_def, pow_one, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu := (ht.const_mul (16*M)).sqrt
  rw [mul_zero, sqrt_zero] at hu
  filter_upwards [eventually_gt_atTop (0:ℕ), hu.eventually (ge_mem_nhds zero_lt_one)]
    with n hn hs
  intro η τ hη _
  apply original_control_fixed hδ hR hη τ hn hM
  rwa [mul_div_assoc]

end GraphClustering.Path
end
