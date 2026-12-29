module

public import PressureOriginalPairDerivation

/-! The ordered pair distribution obtained by weighting independent uniform colours,
and the fixed uniform component in its central product-sign tilt. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Paper

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

def mixtureProb (δ ω₀ : ℝ) := min (1/2) (δ^2*(1-ω₀)^2/2)

theorem mixtureProb_pos (hd : 0 < δ) (h0 : ω₀ < 1) : 0 < mixtureProb δ ω₀ := by
  have hu : 0 < 1-ω₀ := by linarith
  unfold mixtureProb
  positivity

theorem mixtureProb_lt (δ ω₀ : ℝ) : mixtureProb δ ω₀ < 1 :=
  (min_le_left _ _).trans_lt (by norm_num)

theorem tilt_small (hr : 0 < ρ) (hc : Center ρ ω z) : |z/ρ| ≤ |ω| := by
  obtain ⟨hu,hω⟩ := Original.center_parameter hr hc
  let t := z/ρ
  have ht : 1+ρ*t^2 ≤ 1+ρ := by
    have hv := sq_le_sq.mpr ((abs_le.mpr hu).trans (le_abs_self _))
    nlinarith [mul_le_mul_of_nonneg_left hv hr.le]
  rw [hω,Original.overlap,abs_div ((1+ρ)*(z/ρ)),abs_mul,abs_of_pos (by positivity : 0 < 1+ρ),
    abs_of_pos (by positivity : 0 < 1+ρ*(z/ρ)^2),le_div_iff₀ (by positivity),mul_comm]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

theorem law_total (hr : 0 < ρ) (hr' : ρ < 1) (he : τ*σ = ρ) (hc : Center ρ ω z) :
    ∑ j, Original.law τ σ (z/ρ) j = 1 := by
  have h : 0 < penalty ρ z := zero_lt_one.trans_le (penalty_range hr hr'.le hc.1).1
  rw [← Original.law_eq hr hr' he hc]
  unfold tilted
  rw [← sum_div,← normalizer,Original.biased_normalizer hr hr' he hc]
  exact div_self (inv_pos.mpr h).ne'

/-- Positivity remains valid when the tilt suppresses one product-sign class. -/
theorem law_nonneg (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (he : τ*σ = ρ) (hc : Center ρ ω z) (j : Color × Color) :
    0 ≤ Original.law τ σ (z/ρ) j := by
  have hu : |z/ρ| ≤ 1 := abs_le.mpr (Original.center_parameter hr hc).1
  have h (i : Color) : 0 ≤ factor (z/ρ) i := by
    have h₁ : |z/ρ * spin i| ≤ 1 := by simpa only [abs_mul,abs_spin,mul_one] using hu
    unfold factor
    linarith [(abs_le.mp h₁).1]
  have h₁ := hd.trans_le (edge_range hd ht j.1.1 j.2.1).1
  have h₂ := hd.trans_le (edge_range hd hs j.1.2 j.2.2).1
  have h₃ := h j.1
  have h₄ := h j.2
  rw [Original.law,he,interaction]
  positivity

theorem numerator_global (m : ℕ) (N : State Color) (hd : 0 < δ)
    (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ ω z) :
    totalMass m (Original.law τ σ (z/ρ)) N ≤ 1 := by
  let P := Original.law τ σ (z/ρ)
  have hp := law_nonneg hd ht hs hr he hc
  have hh := law_total hr (by linarith) he hc
  calc
    _ ≤ ∑ f : Slot m → Color, pairMass P f := by
      refine sum_le_sum fun f _ => ?_
      split
      · exact le_rfl
      · exact prod_nonneg fun _ _ => hp _
    _ = ∏ _i : Fin m, ∑ c : Color × Color, P c := by
      rw [Fintype.prod_sum (κ := fun _ => Color × Color) (fun _ => P)]
      refine Fintype.sum_equiv (unzip m Color).symm _ _ fun f => ?_
      rfl
    _ = 1 := by simp [P,hh]

/-- For central overlaps there is a uniform component independent of the histogram. -/
theorem law_lower (h0 : ω₀ < 1) (hw : |ω| ≤ ω₀)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ ω z) (j : Color × Color) :
    mixtureProb δ ω₀ * iid (Original.biased 0) j ≤ Original.law τ σ (z/ρ) j := by
  have hh := sub_pos.mpr h0
  have hu : |z/ρ| ≤ ω₀ := (tilt_small hr hc).trans hw
  have hf (i : Color) : 1-ω₀ ≤ factor (z/ρ) i :=
    (factor_range hh (by linarith) i).1
  have hp : δ^2 ≤ interaction τ σ j := by
    rw [sq,interaction]
    exact mul_le_mul (edge_range hd ht _ _).1 (edge_range hd hs _ _).1 hd.le
      (hd.le.trans (edge_range hd ht _ _).1)
  have hx : (1-ω₀)^2 ≤ factor (z/ρ) j.1 * factor (z/ρ) j.2 := by
    rw [sq]
    exact mul_le_mul (hf _) (hf _) hh.le (hh.le.trans (hf _))
  have hv : 1+ρ*(z/ρ)^2 ≤ 2 := by
    have h := sq_le_sq.mpr ((hu.trans h0.le).trans (le_abs_self _))
    nlinarith [mul_le_mul_of_nonneg_left h hr.le]
  have ha : iid (Original.biased 0) j = 1/16 := by norm_num [iid,Original.biased,factor]
  rw [ha,Original.law,he]
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 1/16)) ?_
  rw [show δ^2*(1-ω₀)^2/2 * (1/16) = δ^2/16 * ((1-ω₀)^2/2) by ring]
  exact mul_le_mul (div_le_div_of_nonneg_right hp (by norm_num))
    (div_le_div₀ ((sq_nonneg _).trans hx) hx (by positivity) hv)
    (by positivity) (div_nonneg ((sq_nonneg _).trans hp) (by norm_num))

end GraphClustering.PairCount.Paper
end
