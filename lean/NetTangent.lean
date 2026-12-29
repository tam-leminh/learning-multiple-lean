module

public import NetBox

/-! A quadratic lower remainder for the level constraint at fixed interaction. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


def curvature (δ τ₀ c : ℝ) := min c (2 * (δ*τ₀^2) * (c*(1/8)^2) * c)

theorem curvature_pos (hd : 0 < δ) (ht : 0 < τ₀) (hc : 0 < c) :
    0 < curvature δ τ₀ c := by unfold curvature; positivity

def energy (η : Param ℓ) (t : ℝ) (e : Triple ℓ) :=
  vertexQ η e.1 e.1 + factor η t * (edgeQ η e.2.1 e.2.1)^2

def slopeR (η : Param ℓ) (e : Triple ℓ) :=
  4 * factor η e.2.2 * edgeQ η e.2.1 e.2.1

def linear (η : Param ℓ) (e f : Triple ℓ) :=
  2 * vertexQ η e.1 (f.1-e.1) + slopeR η e * edgeQ η e.2.1 (f.2.1-e.2.1)

omit [NeZero ℓ] in
theorem expansion (η : Param ℓ) (w : ℕ → ℝ) (u v : Vec ℓ) :
    gram η w v v = gram η w u u + 2 * gram η w u (v-u) + gram η w (v-u) (v-u) := by
  have hh := gram_quad η w u (v-u) 1
  rw [one_smul,add_sub_cancel,one_mul,one_pow,one_mul,gram_symm η w (v-u) u,← two_mul] at hh
  exact hh

theorem quadratic_step {x y d r : ℝ} (he : y = x + 2*d + r)
    (h : 0 ≤ t) (hb : c ≤ 2*t*x*r) : 4*t*x*d + c ≤ t*(y^2-x^2) := by
  have h₁ := mul_nonneg h (sq_nonneg (y-x))
  have h₂ := congrArg (fun z => 2*t*x*z) he
  nlinarith only [h₁,h₂,hb]

theorem Range.expand_edge (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e)
    (v : Vec ℓ) :
    slopeR η e * edgeQ η e.2.1 (v-e.2.1) + curvature δ τ₀ c * ‖v-e.2.1‖^2 ≤
      factor η e.2.2 * ((edgeQ η v v)^2-(edgeQ η e.2.1 e.2.1)^2) := by
  have hc := h.coercive.positive
  have hd := h.pos
  have ht := h.weak
  have hx := (h.edge_bounds he).1
  have hy := (h.factor_bounds he).1
  have hx' := le_trans (by positivity) hx
  have hy' := le_trans (by positivity) hy
  refine quadratic_step (expansion η (sizeMass η) _ v) hy' ?_
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)) ?_
  rw [mul_assoc _ c]
  exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num)) hx
    (by positivity) (by positivity)) (h.coercive.edge _) (by positivity) (by positivity)

def blockDist (e f : Triple ℓ) := dist (e.1,e.2.1) (f.1,f.2.1)

omit [NeZero ℓ] in
theorem block_sq (e f : Triple ℓ) :
    blockDist e f ^ 2 ≤ ‖f.1-e.1‖^2 + ‖f.2.1-e.2.1‖^2 := by
  rw [blockDist,dist_comm,Prod.dist_eq,dist_eq_norm,dist_eq_norm]
  rcases le_total ‖f.1-e.1‖ ‖f.2.1-e.2.1‖ with h|h
  · rw [max_eq_right h]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [max_eq_left h]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Range.tangent (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e) (f : Triple ℓ) :
    linear η e f + curvature δ τ₀ c * blockDist e f ^ 2 ≤
      energy η e.2.2 f - cost η e := by
  have hc := curvature_pos h.pos h.weak h.coercive.positive
  have hh := mul_le_mul_of_nonneg_left (block_sq e f) hc.le
  have hv := expansion η (mass η) e.1 f.1
  have hv' : curvature δ τ₀ c * ‖f.1-e.1‖^2 ≤ vertexQ η (f.1-e.1) (f.1-e.1) :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans (h.coercive.vertex _)
  have hr := h.expand_edge he f.2.1
  unfold linear energy cost vertexQ at *
  linarith only [hh,hv,hv',hr]

end GraphClustering.CandidateNet
end
