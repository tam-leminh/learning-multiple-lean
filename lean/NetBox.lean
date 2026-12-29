module

public import NetCoercivity

/-! Bounds on the two posterior forms and the path coefficient on the enlarged box. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


structure Range (η : Param ℓ) (δ R τ₀ τ B c : ℝ) : Prop where
  pos : 0 < δ
  box : InBox δ R η
  weak : 0 < τ₀
  strong : τ < 1
  limit : B < 1
  coercive : Coercive η c

structure Valid (η : Param ℓ) (τ₀ τ B : ℝ) (e : Triple ℓ) : Prop
    extends Admissible η τ B e where
  low : τ₀ ≤ |e.2.2|

def factor (η : Param ℓ) (t : ℝ) := mean η * t^2 / (1 - cg η * t^2)

def cost (η : Param ℓ) (e : Triple ℓ) :=
  vertexQ η e.1 e.1 + factor η e.2.2 * (edgeQ η e.2.1 e.2.1)^2

omit [NeZero ℓ] in
theorem weighted_bounds (hδ : 0 < δ) (hη : InBox δ R η) (hu : ∀ i, a ≤ u i)
    (hu' : ∀ i, u i ≤ b) :
    a ≤ ∑ i, η.1 i * u i ∧ ∑ i, η.1 i * u i ≤ b := by
  have h (z : ℝ) : ∑ i, η.1 i * z = z := by rw [← sum_mul,hη.total,one_mul]
  exact ⟨(h a).symm.trans_le (sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hu i) (hδ.le.trans (hη.weight i))),
    (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hu' i)
      (hδ.le.trans (hη.weight i))).trans_eq (h b)⟩

omit [NeZero ℓ] in
theorem Range.mean (h : Range η δ R τ₀ τ B c) : δ ≤ mean η ∧ mean η ≤ R :=
  weighted_bounds h.pos h.box h.box.rate h.box.rate_le

omit [NeZero ℓ] in
theorem Range.r_norm (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e) :
    1/8 ≤ ‖e.2.1‖ := by
  refine he.avg_min.trans (weighted_bounds h.pos h.box he.r_nonneg (fun i => ?_)).2
  exact (le_abs_self _).trans (norm_le_pi_norm e.2.1 i)

theorem Range.factor_bounds (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e) :
    δ * τ₀^2 ≤ factor η e.2.2 ∧ factor η e.2.2 ≤ R / (1-B) := by
  have hp := h.pos
  have ht := h.weak
  have hden : 0 < 1 - cg η * e.2.2^2 := sub_pos.mpr (he.subcritical.trans_lt h.limit)
  have hm := h.mean
  have hmin := pow_le_pow_left₀ ht.le he.low 2
  rw [sq_abs] at hmin
  constructor
  · rw [factor,le_div_iff₀ hden]
    exact (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (mul_nonneg (cg_pos hp h.box).le (sq_nonneg _)))).trans
      (mul_le_mul hm.1 hmin (sq_nonneg _) (hp.le.trans hm.1))
  · have hm' := pow_le_pow_left₀ (abs_nonneg e.2.2) (he.abs_le.trans h.strong.le) 2
    rw [sq_abs,one_pow] at hm'
    exact div_le_div₀ (hp.le.trans (hm.1.trans hm.2))
      ((mul_le_of_le_one_right (hp.le.trans hm.1) hm').trans hm.2) (sub_pos.mpr h.limit)
      (sub_le_sub_left he.subcritical _)

theorem Range.cost_eq (h : Range η δ R τ₀ τ B c) (e : Triple ℓ) :
    cost η e = rawProduct η e e := by
  have hv := gram_hasSum h.pos h.box (fun k => (mass_pos h.pos h.box k).le)
    (mass_hasSum h.box).summable e.1 e.1
  have hr := gram_hasSum h.pos h.box (sizeMass_nonneg h.pos h.box)
    (sizeMass_hasSum h.pos h.box).summable e.2.1 e.2.1
  unfold rawProduct vertexProduct endpointProduct
  rw [hv.tsum_eq,hr.tsum_eq,cost,vertexQ,edgeQ,factor]
  ring

theorem gram_range (hδ : 0 < δ) (hη : InBox δ R η) {w : ℕ → ℝ}
    (hw : ∀ k, 0 ≤ w k) (hs : HasSum w 1)
    (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ a) (hv : ∀ i, 0 ≤ v i)
    (hv' : ∀ i, v i ≤ b) : 0 ≤ gram η w u v ∧ gram η w u v ≤ a*b := by
  have hh := gram_hasSum hδ hη hw hs.summable u v
  refine ⟨HasSum.nonneg (fun k => mul_nonneg (hw k) (mul_nonneg (avg_nonneg hδ hη hu k)
    (avg_nonneg hδ hη hv k))) hh,?_⟩
  have ha := (hu 0).trans (hu' 0)
  exact (hasSum_le (fun k => mul_le_mul_of_nonneg_left
    (mul_le_mul (avg_le hδ hη hu' k) (avg_le hδ hη hv' k) (avg_nonneg hδ hη hv k) ha)
    (hw k)) hh (hs.mul_right (a*b))).trans_eq (one_mul _)

theorem Range.edge_bounds (h : Range η δ R τ₀ τ B c) (he : Valid η τ₀ τ B e) :
    c*(1/8)^2 ≤ edgeQ η e.2.1 e.2.1 ∧ edgeQ η e.2.1 e.2.1 ≤ 4 := by
  refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num)
    (h.r_norm he) 2) h.coercive.positive.le).trans (h.coercive.edge _),?_⟩
  exact (gram_range h.pos h.box (sizeMass_nonneg h.pos h.box) (sizeMass_hasSum h.pos h.box)
    he.r_nonneg he.r_le he.r_nonneg he.r_le).2.trans_eq (by norm_num)

end GraphClustering.CandidateNet
end
