module

public import EmpiricalCoefficients
public import PressureBound

/-! The population experiment under edge bounds uniform in the mixture weights. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Path
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}


abbrev law (P : Population ℓ) (n : ℕ) := vertexLaw n P.η P.τ P.b

structure Regime (P : Population ℓ) (n : ℕ) (R : ℝ) : Prop where
  valid : Valid P.η P.τ R
  size : 12*R ≤ n

theorem Regime.pos (h : Regime P n R) : 0 < n := by
  exact_mod_cast (show (0:ℝ) < n by linarith [h.size,h.valid.big])

theorem Regime.edge (h : Regime P n R) (x : Fin n → Label ℓ) (e : Edge n) :
    0 ≤ edgeRate P.η P.τ x e ∧ edgeRate P.η P.τ x e ≤ 1/2 := by
  rw [edgeRate]
  split
  · obtain ⟨hp,hu⟩ := h.valid.prob n (x e.1) (x e.2)
    have hn := h.pos
    exact ⟨hp,hu.trans ((div_le_iff₀ (by positivity)).mpr (by linarith [h.size,h.valid.big]))⟩
  · norm_num

theorem Regime.weight_nonneg (h : Regime P n R) (y : Outcome n ℓ) :
    0 ≤ weight P.η P.τ y := by
  refine mul_nonneg (prod_nonneg fun _ _ => h.valid.nonneg _) (prod_nonneg fun e _ => ?_)
  obtain ⟨h₁,h₂⟩ := h.edge y.1 e
  unfold coin
  split <;> linarith

theorem Regime.prob [NeZero ℓ] (h : Regime P n R) : IsProbabilityMeasure (law P n) := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  exact vertexLaw_valid hδ hη P.interaction.le fun x e =>
    (h.edge x e).2.trans (by norm_num)

theorem Regime.joint_nonneg [NeZero ℓ] (h : Regime P n R) (x : Fin n → Label ℓ)
    (g : Graph n) (a : Fin n → Fin ℓ) : 0 ≤ jointMass P.η P.τ x g a := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  exact mul_nonneg (h.weight_nonneg (x,g))
    (prod_nonneg fun _ _ => (posterior_pos hδ hη _ _).le)

theorem Regime.integrate [NeZero ℓ] (h : Regime P n R)
    {F : Vertex n ℓ → ℝ} {G : Outcome n ℓ → ℝ}
    (hm : Measurable F) (hi : Integrable F (law P n))
    (hc : ∀ x g a, (∫ t, F ((x,g,a), t) ∂loadingLaw P.b x) = G (x,g)) :
    (∫ v, F v ∂law P n) = ∑ y, weight P.η P.τ y * G y := by
  obtain ⟨δ,B,hδ,hη,_⟩ := P.common_box P
  unfold law vertexLaw at hi ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi),Fintype.sum_prod_type]
  refine sum_congr rfl fun x hx => ?_
  have hi' := integrable_finsetSum_measure.mp hi x hx
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi')]
  refine sum_congr rfl fun g hg => ?_
  have hi'' := integrable_finsetSum_measure.mp hi' g hg
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hi'')]
  change _ = ((∏ i, labelWeight P.η (x i)) * ∏ e, coin (edgeRate P.η P.τ x e) (g e)) * G (x,g)
  rw [← jointMass_marginal hδ hη,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (h.joint_nonneg x g a),
    smul_eq_mul,integral_map (by fun_prop) hm.aestronglyMeasurable,hc]

end GraphClustering.Empirical
end
