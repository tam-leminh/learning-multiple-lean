module

public import PairEstimate

/-! The reference distribution with the observed product-sign bias and uniform first sign.
The pair tilt is exactly the one in the manuscript, including at overlap ±1. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

def biased (ω : ℝ) (i : Color) := factor ω i / 4

theorem biased_sum (ω : ℝ) : ∑ i, biased ω i = 1 := by
  simp [Color,Fintype.sum_prod_type,biased,factor,spin,bit]
  ring

theorem biased_spin (ω : ℝ) : avg (biased ω) spin = ω := by
  simp [avg,Color,Fintype.sum_prod_type,biased,factor,spin,bit]
  ring

theorem biased_left (ω : ℝ) : avg (biased ω) (fun i => bit i.1) = 0 := by
  simp [avg,Color,Fintype.sum_prod_type,biased,factor,spin,bit]
  ring

theorem biased_right (ω : ℝ) : avg (biased ω) (fun i => bit i.2) = 0 := by
  simp [avg,Color,Fintype.sum_prod_type,biased,factor,spin,bit]

/-- The two single-sign biases control the deviation within each product-sign group. -/
theorem diff_formula (hh : ∑ i, a i = 1) (i : Color) :
    a i - biased (avg a spin) i =
      (bit i.1 * avg a (fun j => bit j.1) + bit i.2 * avg a (fun j => bit j.2))/4 := by
  rcases i with ⟨x,y⟩
  simp [Color,Fintype.sum_prod_type] at hh
  cases x <;> cases y <;>
    simp [avg,Color,Fintype.sum_prod_type,biased,factor,spin,bit] <;> linarith

theorem diff_bound (hh : ∑ i, a i = 1) (hb : Balanced a K) (i : Color) :
    |a i - biased (avg a spin) i| ≤ K / 2 := by
  rw [diff_formula hh,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have h := abs_add_le (bit i.1 * avg a (fun j => bit j.1))
    (bit i.2 * avg a (fun j => bit j.2))
  rw [abs_mul,abs_mul,abs_bit,abs_bit] at h
  linarith [hb.1,hb.2]

def opposite (i : Color) : Color := (!i.1,!i.2)

theorem group_mass (hh : ∑ i, a i = 1) (i : Color) :
    a i + a (opposite i) = 2 * biased (avg a spin) i := by
  rcases i with ⟨x,y⟩
  simp [Color,Fintype.sum_prod_type] at hh
  cases x <;> cases y <;>
    simp [avg,Color,Fintype.sum_prod_type,biased,factor,spin,bit,opposite] <;>
    linarith

theorem biased_lower (hh : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i) (i : Color) :
    a i / 2 ≤ biased (avg a spin) i := by linarith [group_mass hh i,ha (opposite i)]

theorem biased_normalizer (hr : 0 < ρ) (hr' : ρ < 1) (he : τ*σ = ρ)
    (hc : Center ρ ω z) :
    normalizer (biased ω) (factor z) (interaction τ σ) = (penalty ρ z)⁻¹ := by
  have hn : Center ρ (avg (biased ω) spin) z := by rwa [biased_spin]
  have hv := constant_moments hr hr' (biased_sum ω) hn
  rw [normalize_formula,he,← hv, factor_moment _ (fun i => bit i.1) (hc.1.trans_lt hr'),
    factor_moment _ (fun i => bit i.2) (hc.1.trans_lt hr'),spin_left,spin_right,
    biased_left,biased_right]
  ring

theorem bias_factor (hr : 0 < ρ) (hc : Center ρ ω z) (i : Color) :
    factor ω i * penalty ρ z = factor (z/ρ) i * factor z i := by
  unfold factor penalty
  field_simp
  linear_combination spin i * hc.2 - z^2 * spin_sq i

/-- Independent uniform colours, weighted by the interaction, then by the product-sign tilt. -/
def law (τ σ t : ℝ) (e : Color × Color) :=
  interaction τ σ e / 16 * (factor t e.1 * factor t e.2 / (1+τ*σ*t^2))

theorem law_eq (hr : 0 < ρ) (hr' : ρ < 1) (he : τ*σ = ρ) (hc : Center ρ ω z) :
    tilted (biased ω) (factor z) (interaction τ σ) = law τ σ (z/ρ) := by
  funext e
  have h : 0 < penalty ρ z := lt_of_lt_of_le zero_lt_one (penalty_range hr hr'.le hc.1).1
  have hv (i : Color) : 0 < factor z i := (sub_pos.mpr (hc.1.trans_lt hr')).trans_le
    (factor_range (sub_pos.mpr (hc.1.trans_lt hr')) (by linarith [hc.1]) _).1
  have hf (i : Color) : biased ω i = factor (z/ρ) i * factor z i / penalty ρ z / 4 := by
    rw [biased,← bias_factor hr hc,mul_div_cancel_right₀ _ h.ne']
  have hp : 1+τ*σ*(z/ρ)^2 = penalty ρ z := by rw [he,penalty]; field_simp
  rw [tilted,biased_normalizer hr hr' he hc,adjusted,iid,iid,law,hp,hf,hf]
  have h₁ := hv e.1
  have h₂ := hv e.2
  field_simp
  ring

/-- The tilted law dominates the empirical product even when a whole group disappears. -/
theorem law_pairs (hh : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg a spin) z) :
    Pairs a (law τ σ (z/ρ)) (share δ/4) := by
  have h (i) := biased_lower hh ha i
  have hb (i) : 0 ≤ biased (avg a spin) i := (div_nonneg (ha i) (by norm_num : (0:ℝ) ≤ 2)).trans (h i)
  obtain ⟨_,hp⟩ := tilt_pair hb (biased_sum _) hd ht hs (hc.1.trans hr')
  rw [← law_eq hr (by linarith) he hc]
  refine ⟨hp.prob,?_,by have := hp.pos; positivity,by linarith [hp.small]⟩
  intro e
  apply le_trans _ (hp.lower e)
  rw [iid,iid,show share δ/4 * (a e.1 * a e.2) = share δ * (a e.1/2 * (a e.2/2)) by ring]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (h _) (h _) (div_nonneg (ha _) (by norm_num)) (hb _)) hp.pos.le

end GraphClustering.PairCount.Original
end
