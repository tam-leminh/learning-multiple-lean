module

public import NetFitSelect
public import DegreeResult

/-! Uniform deterministic stability and the histogram concentration bound
for the same arithmetic estimator at all polynomial confidence levels. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree NetEval

variable {ℓ n : ℕ} {δ R : ℝ}

theorem loss_dist {z x y : Fin (2*ℓ) → ℝ} (h : loss z x ≤ loss z y) :
    dist x z ≤ Real.sqrt (2 * ℓ) * dist y z := by
  have hlo : dist x z ≤ Real.sqrt (loss z x) := by
    apply (dist_pi_le_iff (by positivity)).mpr
    intro k
    rw [Real.dist_eq]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f := fun i => (x i - z i)^2) (fun _ _ => sq_nonneg _) (mem_univ k)
  apply (hlo.trans (Real.sqrt_le_sqrt h)).trans
  rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ∑ _ : Fin (2*ℓ), dist y z ^ 2 := by
      apply sum_le_sum
      intro i _
      have hi := (dist_pi_le_iff dist_nonneg).mp (le_refl (dist y z)) i
      rw [Real.dist_eq] at hi
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = _ := by simp

variable [NeZero ℓ]

theorem fit_accuracy (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, 0 < n → ∀ z : Fin (2*ℓ) → ℝ, ∀ η : Param ℓ, InBox δ R η →
      paramDistance (fit δ R n z) η ≤ B * (1 / n + dist z (first η)) := by
  have hδ' : 0 < δ/2 := by positivity
  have hR' : δ/2 ≤ R+1 := by linarith
  obtain ⟨L,hL,hinv⟩ := first_inverse_lipschitz (ℓ := ℓ) hδ' hR'
  obtain ⟨U,hU,hfwd⟩ := first_lipschitz (ℓ := ℓ) hδ' hR'
  let K := Real.sqrt (2 * ℓ)
  let E := (R+1)^2
  let B := E + K * (E + U*ℓ + 1) + 1
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hE : 0 ≤ E := sq_nonneg _
  have hB : 0 < B := by unfold B; positivity
  refine ⟨K * (L * B) + 1, by positivity, ?_⟩
  intro n hn z η hη
  let d := scale δ R
  let ξ := fit δ R n z
  let t := 1 / (n:ℝ) + dist z (first η)
  let p : Param ℓ → Fin (2*ℓ) → ℝ := approxFirst (d*n) 1
  have hmesh : 1 / (n:ℝ) ≤ t := le_add_of_nonneg_right dist_nonneg
  have herr : dist z (first η) ≤ t := le_add_of_nonneg_left (by positivity)
  have hη' := enlarge hδ hη
  have hn' : n ≤ d*n := Nat.le_mul_of_pos_left _ (scale_pos δ R)
  have hN : R+1 < ((d*n:ℕ):ℝ) := (scale_spec hδ hR hn).2.1.trans_le
    (by exact_mod_cast Nat.le_mul_of_pos_right d hn)
  have hp (θ : Param ℓ) (hθ : InBox (δ/2) (R+1) θ) :
      dist (p θ) (first θ) ≤ E * t := by
    refine (approxFirst_error hδ' hθ hN (by decide : 0 < 1)).trans ?_
    rw [pow_one, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left
      ((one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn')).trans hmesh) hE
  obtain ⟨hξ,_,θ,hθ,hd,hmin⟩ := fit_spec hδ hR hn z hη
  have hθ' : dist (first θ) (first η) ≤ U * (ℓ * t) := by
    refine (hfwd _ _ hθ hη').trans (mul_le_mul_of_nonneg_left (hd.trans ?_) hU.le)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hmesh (by positivity)
  have hθz : dist (p θ) z ≤ (E + U*ℓ + 1) * t := by
    apply (dist_triangle4 _ (first θ) (first η) _).trans
    rw [dist_comm (first η) z]
    linarith only [hp θ hθ, hθ', herr]
  have hξz : dist (p ξ) z ≤ K * ((E + U*ℓ + 1) * t) :=
    (loss_dist hmin).trans (mul_le_mul_of_nonneg_left hθz hK)
  have hfit : dist (first ξ) (first η) ≤ B * t := by
    apply (dist_triangle4 _ (p ξ) z _).trans
    rw [dist_comm (first ξ)]
    unfold B
    linarith only [hp ξ hξ, hξz, herr]
  refine (paramDistance_bounds _ _).2.trans ?_
  have ht : 0 ≤ t := by unfold t; positivity
  rw [add_mul, one_mul]
  apply le_trans _ (le_add_of_nonneg_right ht)
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((hinv _ _ hξ hη').trans
    (mul_le_mul_of_nonneg_left hfit hL.le)) hK

private theorem mesh_le_rate (hn : 0 < n) (he : Real.exp 1 ≤ n) :
    1 / (n : ℝ) ≤ Real.sqrt (Real.log n / n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 1 ≤ Real.log n := (Real.le_log_iff_exp_le (by positivity)).mpr he
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact (mul_le_of_le_one_right (by positivity) (div_le_one_of_le₀ hn' (by positivity))).trans
    (div_le_div_of_nonneg_right hlog (by positivity))

theorem fit_tail (hδ : 0 < δ) (hR : δ ≤ R) (M : ℝ) (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ),
      InBox δ R η → |τ| ≤ 1 →
      graphAvg (n := n) η τ (fun g =>
        if C * Real.sqrt (Real.log n / n) < paramDistance (fit δ R n (histogram ℓ g)) η
        then 1 else 0) ≤ C * (n : ℝ) ^ (-M) := by
  obtain ⟨B,hB,hfit⟩ := fit_accuracy (ℓ := ℓ) hδ hR
  obtain ⟨C,hC,hhistC⟩ := histogram_concentration (ℓ := ℓ) hδ hR M hM
  let D := max C (B * (1 + C))
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨D, hC.trans_le hCD, ?_⟩
  filter_upwards [hhistC, eventually_gt_atTop (0 : ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * R ^ 2 / δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (Real.exp 1))]
    with n hhistn hn hsize he
  intro η τ hη ht
  refine le_trans ?_ ((hhistn η τ hη ht).trans
    (mul_le_mul_of_nonneg_right hCD (Real.rpow_nonneg (Nat.cast_nonneg n) _)))
  apply graph_mono hδ hη ht hsize
  intro g
  let t := Real.sqrt (Real.log n / n)
  by_cases hbad : C * t < dist (histogram ℓ g) (first η)
  · rw [ite_eq_left hbad]
    split <;> norm_num
  · have hgood : paramDistance (fit δ R n (histogram ℓ g)) η ≤ D * t := by
      calc
        _ ≤ B * (1 / n + dist (histogram ℓ g) (first η)) := hfit n hn _ η hη
        _ ≤ B * (t + C * t) := mul_le_mul_of_nonneg_left
          (add_le_add (mesh_le_rate hn he) (le_of_not_gt hbad)) hB.le
        _ = B * (1 + C) * t := by ring
        _ ≤ D * t := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
    rw [ite_eq_right (not_lt.mpr hgood), ite_eq_right hbad]

end GraphClustering.NetFit
end
