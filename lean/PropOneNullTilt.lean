module

public import PropOneNullFlat

/-! Uniform control of the graph exponential moment for the overlap of two sign samples. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


def quadCost (δ T : ℝ) := 16 + T*16/δ + 9*heightMax δ T

theorem quadCost_pos (hd : 0 < δ) (ht : 0 < T) : 0 < quadCost δ T := by
  have := heightMax_pos hd ht
  unfold quadCost
  positivity

private theorem prodS_le [NeZero ℓ] (h : Range P δ T) :
    prodS P P ≤ 16 + T*16/δ := by
  obtain ⟨d,hd,hP⟩ := h.box
  have ht := zero_lt_one.trans_le h.big
  have hτ := h.self.product.2.trans (sub_le_self _ h.pos.le)
  have hu := mul_le_mul h.degree_hi hτ h.self.sign.le ht.le
  have hj : joint P P ^ 2 ≤ 16 :=
    (pow_le_pow_left₀ h.self.positive_J.le h.self.bounds_J.2 2).trans (by norm_num)
  rw [prodS,rawProduct,P.mean_eq]
  refine add_le_add (vertexProduct_bounds hd hP h.admissible h.admissible).2.2 ?_
  refine div_le_div₀ (by positivity) ?_ h.pos ?_
  · exact mul_le_mul (hu.trans_eq (mul_one _)) hj (sq_nonneg _) ht.le
  · change δ ≤ 1 - cg P.η * (P.τ * P.τ)
    linarith only [h.self.subcritical]

theorem exponent_le [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T) (u : ℝ) :
    Reference.exponent n (prodS P P) (P.τ*P.τ) (tangent P P) K u ≤
    quadCost δ T * n * u^2 := by
  have hn : (0:ℝ) ≤ n := by positivity
  have hh := heightMax_pos h.pos (zero_lt_one.trans_le h.big)
  have hk := s.positive
  have hl := s.length.trans (mul_le_of_le_one_left hn h.small)
  have ha := mul_le_mul h.self.height_upper
    (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 9)) (by positivity) hh.le
  have hq := mul_le_mul_of_nonneg_left (prodS_le h) hn
  have hm := mul_nonneg hn h.self.prodS_nonneg
  rw [Reference.exponent,quadCost]
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hq (sq_nonneg u),mul_nonneg hm (sq_nonneg u)]

def tilt (P : Population ℓ) (δ T K u : ℝ) (c : ℝ≥0∞) : GraphTest n ℓ :=
  fun g _ x z j t =>
    if window P (degree g) δ (Reference.cap δ T) K (T+1) x z ∧
      window P (degree g) δ (Reference.cap δ T) K (T+1) j t then
      graphMult P g x * graphMult P g j *
        (ex (Pressure.interactionSum (Pressure.root z) u (marks x) j t) * c)
    else 0

theorem tilt_bound [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T) (u : ℝ) (c : ℝ≥0∞) :
    jointMean P P (tilt (n := n) P δ T K u c) ≤
      c * ENNReal.ofReal (uniformCost δ T K * exp (quadCost δ T * n * u^2)) := by
  have hs : Reference.supported P P δ (Reference.cap δ T) K (T+1) u c
      (tilt (n := n) P δ T K u c) := fun _ _ _ _ _ _ _ => le_rfl
  refine (joint_bound (s.ready h.self) hs).trans (mul_le_mul_right
    (ENNReal.ofReal_le_ofReal ?_) _)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (exponent_le s h u))
    (uniformCost_pos h.pos (zero_lt_one.trans_le h.big) K).le

end GraphClustering.Recovery
end
