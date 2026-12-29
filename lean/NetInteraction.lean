module

public import NetDiameter
public import NetLipschitz

/-! When feature strength is fixed, the moment coordinates determine the interaction magnitude. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


theorem Range.energy_lip (h : Range η δ R τ₀ τ B c) (hL : LipschitzCost ℓ δ R τ B L)
    (he : Valid η τ₀ τ B e) (hf : Valid η τ₀ τ B f) :
    |cost η e - energy η e.2.2 f| ≤ L * blockDist e f := by
  let y : Triple ℓ := (f.1,f.2.1,e.2.2)
  have hy : Admissible η τ B y :=
    { hf.toAdmissible with abs_le := he.abs_le, subcritical := he.subcritical }
  have hx := hL η η e y h.box h.box he.toAdmissible hy
  rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,triple_dist,
    show y.2.2 = e.2.2 from rfl,sub_self,abs_zero,max_eq_left
      (show 0 ≤ blockDist e y from dist_nonneg),← h.cost_eq,← h.cost_eq] at hx
  exact hx

def SameSign (s t : ℝ) := (0 ≤ s ↔ 0 ≤ t)

theorem square_gap (h : SameSign s t) (ht : τ₀ ≤ |s|) :
    τ₀ * |s-t| ≤ |s^2-t^2| := by
  rw [sq_sub_sq,abs_mul]
  refine mul_le_mul_of_nonneg_right (ht.trans ?_) (abs_nonneg _)
  by_cases hs : 0 ≤ s
  · have ht' := h.mp hs
    rw [abs_of_nonneg hs,abs_of_nonneg (add_nonneg hs ht')]
    exact le_add_of_nonneg_right ht'
  have ht' := lt_of_not_ge (mt h.mpr hs)
  rw [not_le] at hs
  rw [abs_of_neg hs,abs_of_neg (add_neg hs ht')]
  linarith

theorem Range.factor_gap (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e)
    (hf : Valid η τ₀ τ B f) (hs : SameSign e.2.2 f.2.2) :
    δ * (τ₀ * |e.2.2-f.2.2|) ≤ |factor η e.2.2 - factor η f.2.2| := by
  have hd := h.pos
  have ht := h.weak
  have ha := sub_pos.mpr (he.subcritical.trans_lt h.limit)
  have hb := sub_pos.mpr (hf.subcritical.trans_lt h.limit)
  have hc := (cg_pos hd h.box).le
  have hh : factor η e.2.2 - factor η f.2.2 =
      Degree.mean η * (e.2.2^2-f.2.2^2) / ((1-cg η * e.2.2^2) * (1-cg η * f.2.2^2)) := by
    unfold factor
    rw [div_sub_div _ _ ha.ne' hb.ne']
    ring
  have hm := h.mean.1
  rw [hh,abs_div,abs_of_pos (mul_pos ha hb),abs_mul,abs_of_pos (hd.trans_le hm),
    le_div_iff₀ (mul_pos ha hb)]
  have hl := (mul_le_of_le_one_left hb.le
    (sub_le_self 1 (mul_nonneg hc (sq_nonneg e.2.2)))).trans
    (sub_le_self 1 (mul_nonneg hc (sq_nonneg f.2.2)))
  exact (mul_le_of_le_one_right (by positivity) hl).trans
    (mul_le_mul hm (square_gap hs he.low) (by positivity) (hd.le.trans hm))

def sensitivity (δ τ₀ c : ℝ) := δ*τ₀*(c*(1/8)^2)^2

theorem sensitivity_pos (hd : 0 < δ) (ht : 0 < τ₀) (hc : 0 < c) :
    0 < sensitivity δ τ₀ c := by unfold sensitivity; positivity

theorem Range.interaction_gap (h : Range η δ R τ₀ τ B c)
    (hL : LipschitzCost ℓ δ R τ B L) (he : Valid η τ₀ τ B e)
    (hf : Valid η τ₀ τ B f) (hs : SameSign e.2.2 f.2.2) :
    sensitivity δ τ₀ c * |e.2.2-f.2.2| ≤ L * blockDist e f + |cost η e - cost η f| := by
  have hc := h.coercive.positive
  have ha := h.factor_gap he hf hs
  have hb := pow_le_pow_left₀ (by positivity) (h.edge_bounds hf).1 2
  have hh := mul_le_mul ha hb (sq_nonneg _) (abs_nonneg _)
  have heq : energy η e.2.2 f - cost η f =
      (factor η e.2.2 - factor η f.2.2) * (edgeQ η f.2.1 f.2.1)^2 := by
    unfold energy cost
    ring
  calc
    _ ≤ |energy η e.2.2 f - cost η f| := by
      rw [heq,abs_mul,abs_of_nonneg (sq_nonneg (edgeQ η f.2.1 f.2.1))]
      unfold sensitivity
      exact le_trans (le_of_eq (by ring)) hh
    _ ≤ _ := by
      refine (abs_sub_le _ (cost η e) _).trans (add_le_add_left ?_ _)
      rw [abs_sub_comm]
      exact h.energy_lip hL he hf

end GraphClustering.CandidateNet
end
