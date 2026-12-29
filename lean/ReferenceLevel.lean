module

public import ReferenceClass

/-! Uniform scalar bounds and the profile identity for common recovery parameter. -/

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


def surplus (δ T : ℝ) := δ*δ*(lowerJ δ T)^2

theorem surplus_pos (hd : 0 < δ) (ht : 0 < T) : 0 < surplus δ T := by
  have hj := lowerJ_pos hd ht
  unfold surplus
  positivity

theorem Range.phi [NeZero ℓ] (h : Range P δ T) : 1 + surplus δ T ≤ P.Phi := by
  obtain ⟨d,hd,hP⟩ := h.box
  rw [← P.raw_product,rawProduct,P.mean_eq,← sq P.triple.2.2,P.graph_level]
  refine add_le_add (vertex_one hd hP h.admissible) ?_
  have hj := lowerJ_pos h.pos (zero_lt_one.trans_le h.big)
  have hu : 0 ≤ P.B := by rw [← P.graph_level]; exact mul_nonneg (cg_pos hd hP).le (sq_nonneg _)
  have hs : 0 < 1-P.B := by linarith [h.graph,h.pos]
  have hp := h.pos
  rw [le_div_iff₀ hs]
  have hn := surplus_pos hp (zero_lt_one.trans_le h.big)
  refine (mul_le_of_le_one_right hn.le (sub_le_self _ hu)).trans ?_
  change δ*δ*lowerJ δ T ^ 2 ≤ P.D*P.τ^2*joint P P ^ 2
  have hp' := P.degree_pos
  gcongr
  · exact h.mean_lower
  · exact h.tau_lo
  · exact h.self.bounds_J.1

theorem Range.phi_one [NeZero ℓ] (h : Range P δ T) : 1 < P.Phi :=
  (lt_add_of_pos_right 1 (surplus_pos h.pos (zero_lt_one.trans_le h.big))).trans_le h.phi

theorem Range.strength_sq [NeZero ℓ] (h : Range P δ T) : P.ν^2 ≤ 2 :=
  (le_mul_of_one_le_right (sq_nonneg _) h.phi_one.le).trans h.signal

theorem Range.level_pos [NeZero ℓ] (h : Range P δ T) : 0 < level P :=
  mul_pos (pow_pos P.strength _) (zero_lt_one.trans h.phi_one)

theorem gap_self (P : Population ℓ) : gap P P = 0 := by simp [gap,profileDistance]

theorem Partners.unit_gap [NeZero ℓ] (h : Partners P Q δ T) :
    1 - gap P Q ^ 2 / 2 = prodS P Q / (√P.Phi * √Q.Phi) := by
  obtain ⟨d,hd,hP⟩ := h.left.box
  have ht : 1-δ < 1 := sub_lt_self _ h.left.pos
  have h₁ := profile_sq_hasSum hd hP ht ht h.left.admissible
  have h₂ := profile_sq_hasSum hd hP ht ht h.admissible
  have hp := profileProduct_hasSum hd hP ht h.left.admissible h.admissible
  rw [rawNorm_eq hd hP ht h.left.admissible,rawNorm_eq hd hP ht h.admissible,
    P.raw_product,show rawProduct P.η Q.triple Q.triple = Q.Phi by
      rw [← h.same,Q.raw_product]] at hp
  have he : HasSum (fun i => (profile P.η P.triple i - profile P.η Q.triple i)^2)
      (1+1-2*(prodS P Q/(√P.Phi * √Q.Phi))) := by
    refine ((h₁.add h₂).sub (hp.mul_left 2)).congr_fun fun i => ?_
    ring
  rw [gap,profileDistance,h.same,dist_self,max_eq_right (sqrt_nonneg _),
    sq_sqrt (tsum_nonneg fun _ => sq_nonneg _),he.tsum_eq]
  ring

theorem Partners.product_id [NeZero ℓ] (h : Partners P Q δ T) :
    P.ν * Q.ν * prodS P Q = level P * (1-gap P Q ^ 2/2) := by
  have hp := zero_lt_one.trans h.left.phi_one
  have hq := zero_lt_one.trans h.right.phi_one
  have he : level P = P.ν * Q.ν * (√P.Phi * √Q.Phi) := by
    calc
      _ = √(level P * level Q) := by rw [h.matched,← sq,sqrt_sq h.left.level_pos.le]
      _ = _ := by
        rw [sqrt_mul h.left.level_pos.le,level,level,sqrt_mul (sq_nonneg _),
          sqrt_mul (sq_nonneg _),sqrt_sq P.strength.le,sqrt_sq Q.strength.le]
        ring
  rw [h.unit_gap,he,mul_assoc (P.ν*Q.ν),mul_div_cancel₀ _ (by positivity)]

theorem Partners.prodS_nonneg [NeZero ℓ] (h : Partners P Q δ T) : 0 ≤ prodS P Q := by
  obtain ⟨d,hd,hP⟩ := h.left.box
  rw [prodS,rawProduct,P.mean_eq]
  have hs : 0 < 1-cg P.η*(P.τ*Q.τ) := by linarith [h.left.pos,h.subcritical]
  exact add_nonneg (vertexProduct_bounds hd hP h.left.admissible h.admissible).2.1
    (div_nonneg (mul_nonneg (mul_pos P.degree_pos h.sign).le (sq_nonneg _)) hs.le)

theorem Partners.strength_le [NeZero ℓ] (h : Partners P Q δ T) : P.ν*Q.ν ≤ 2 := by
  nlinarith only [sq_nonneg (P.ν-Q.ν),h.left.strength_sq,h.right.strength_sq]

end GraphClustering.Reference
end
