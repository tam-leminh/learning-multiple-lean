module

public import ReferenceLevel

/-! Uniform control of the linear slope, losses and empirical error coefficient. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}
open MeasureTheory
variable {A S ρ M b : ℝ} {j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {T l₀ : ℝ} {e e' : Triple ℓ}


def slopeMax (δ T : ℝ) := (1/δ)/lowerJ δ T
def lossMin (δ T : ℝ) := δ*lowerJ δ T/(8*slopeMax δ T)
def curveMin (δ T : ℝ) := lossMin δ T/2*(δ/4)^2
def heightMax (δ T : ℝ) :=
  (20+δ⁻¹+8*slopeMax δ T+8*(δ/4)⁻¹+30)*(1+2/(δ/4)^2)

theorem slopeMax_pos (hd : 0 < δ) (ht : 0 < T) : 0 < slopeMax δ T :=
  div_pos (by positivity) (lowerJ_pos hd ht)

theorem lossMin_pos (hd : 0 < δ) (ht : 0 < T) : 0 < lossMin δ T :=
  div_pos (mul_pos hd (lowerJ_pos hd ht)) (mul_pos (by norm_num) (slopeMax_pos hd ht))

theorem curveMin_pos (hd : 0 < δ) (ht : 0 < T) : 0 < curveMin δ T := by
  have hp := lossMin_pos hd ht
  unfold curveMin
  positivity

theorem heightMax_pos (hd : 0 < δ) (ht : 0 < T) : 0 < heightMax δ T := by
  have ha := slopeMax_pos hd ht
  unfold heightMax
  positivity

theorem Partners.tangent_lower [NeZero ℓ] (h : Partners P Q δ T) :
    δ/4 ≤ tangent P Q := by
  have hp := h.left.pos
  have hh := h.positive_J
  have hc := h.subcritical
  have hs : δ ≤ 1/(P.τ*Q.τ) - cg P.η := by
    rw [le_sub_iff_add_le,le_div_iff₀ h.sign,add_mul]
    linarith only [hc,mul_le_of_le_one_right hp.le
      (h.product.2.trans (sub_le_self _ hp.le))]
  exact div_le_div₀ (hp.le.trans hs) hs hh h.bounds_J.2

theorem Partners.tangent_upper [NeZero ℓ] (h : Partners P Q δ T) :
    tangent P Q ≤ slopeMax δ T := by
  obtain ⟨d,hd,hP⟩ := h.left.box
  have hn := h.left.pos
  have hp := lowerJ_pos hn (zero_lt_one.trans_le h.left.big)
  refine div_le_div₀ (by positivity) ?_ hp h.bounds_J.1
  exact (sub_le_self _ (cg_pos hd hP).le).trans (one_div_le_one_div_of_le hn h.product.1)

theorem Partners.tangent_pos [NeZero ℓ] (h : Partners P Q δ T) :
    0 < tangent P Q := (div_pos h.left.pos (by norm_num : (0:ℝ) < 4)).trans_le h.tangent_lower

theorem Partners.loss_lower [NeZero ℓ] (h : Partners P Q δ T) :
    lossMin δ T ≤ loss P.η P.triple Q.triple (tangent P Q) := by
  have hj := lowerJ_pos h.left.pos (zero_lt_one.trans_le h.left.big)
  rw [loss,P.mean_eq,lossMin]
  exact div_le_div₀ (mul_pos P.degree_pos h.positive_J).le
    (mul_le_mul h.left.mean_lower h.bounds_J.1 hj.le P.degree_pos.le)
    (mul_pos (by norm_num) h.tangent_pos) (by gcongr; exact h.tangent_upper)

theorem Partners.height_upper [NeZero ℓ] (h : Partners P Q δ T) :
    height (P.τ*Q.τ) (tangent P Q) ≤ heightMax δ T := by
  have hp := h.left.pos
  have ht := h.tangent_pos
  have hr := h.sign
  have hm := slopeMax_pos hp (zero_lt_one.trans_le h.left.big)
  unfold height envelope heightMax
  gcongr
  · exact h.product.1
  · exact h.tangent_upper
  · exact h.tangent_lower
  · exact h.tangent_lower

theorem Partners.pairParams [NeZero ℓ] (h : Partners P Q δ T) :
    PairParams P Q (P.τ*Q.τ) (tangent P Q) (prodS P Q) δ (curveMin δ T) := by
  have hp := h.left.pos
  have ht := zero_lt_one.trans_le h.left.big
  refine ⟨h.same,?_,hp,h.left.tau_hi,h.right.tau_hi,rfl,h.product.1,h.product.2,
    h.subcritical.trans_lt (sub_lt_self _ hp),h.positive_J,rfl,rfl,curveMin_pos hp ht,?_⟩
  · obtain ⟨d,hd,hQ⟩ := h.right.box
    exact h.loads.imp_right fun hl k => (hl.2 k).trans_eq ((given_laws hd hQ).q k).symm
  · have hx := lossMin_pos hp ht
    have hy := hx.trans_le h.loss_lower
    unfold curveMin
    gcongr
    · exact h.loss_lower
    · exact h.tangent_lower

end GraphClustering.Reference
end
