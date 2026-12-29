module

public import ReferenceWeighted

/-! Integrating the graph likelihood and the two latent samples for a fixed pair of directions. -/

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


theorem post_ratio {u : ℝ≥0∞} (hu : u ≠ ⊤)
    {F G : LocalTest n ℓ} (h : ∀ j t, F j t ≤ u * G j t) :
    postMean P d F ≤ u * postMean P d G := by
  rw [← ENNReal.ofReal_toReal hu] at h ⊢
  exact postMean_le h

theorem admissible_pair (h : Q.η = P.η) :
    Admissible P.η 1 (max P.B Q.B) P.triple ∧ Admissible P.η 1 (max P.B Q.B) Q.triple := by
  obtain ⟨δ₀,R₀,hδ,hP,hQ⟩ := P.common_box Q
  constructor
  · exact P.moments.admissible hδ hP P.interaction.le (P.graph_level.trans_le (le_max_left _ _))
  · rw [← h]
    exact Q.moments.admissible hδ hQ Q.interaction.le (Q.graph_level.trans_le (le_max_right _ _))

def graphCost (δ R K L M : ℝ) :=
  ratioCost δ R K L ^ 2 * factorCost δ (K/√δ) L M

theorem graphCost_pos (hd : 0 < δ) (hm : 0 < M) (R K L : ℝ) :
    0 < graphCost δ R K L M := by
  have hx := meshCost_pos hd (K/√δ) L
  have hy := halfCost_pos hm
  unfold graphCost ratioCost factorCost
  positivity

def exponent (n : ℕ) (S ρ A K b : ℝ) :=
  n*S*b^2/2 + height ρ A*(9*(K*√n))*b^2

theorem Ready.restricted [NeZero ℓ] (h : Ready P Q n ρ A S δ M R K)
    (hd : Even (size d)) (hw : window P d δ R K L x z) (b : ℝ) :
    postMean Q d (retained P.η Q d (9*(K*√n)) (K/√δ) (marks x) (pairs d) P.τ b (root z)) ≤
      ENNReal.ofReal (factorCost δ (K/√δ) L M * exp (exponent n S ρ A K b)) := by
  obtain ⟨δ₀,R₀,hδ,hη,_⟩ := P.common_box P
  obtain ⟨he,he'⟩ := admissible_pair h.same
  obtain ⟨hl,hL,_,_,hg,hs⟩ := hw
  have hk := h.K_nonneg
  exact retained_bound h.toPairParams hδ hη he he' hg hs h.first.pos hl hL
    (pairs_eq hd) h.self (by positivity) h.error b

theorem joint_bound [NeZero ℓ] (h : Ready P Q n ρ A S δ M R K)
    {u : ℝ≥0∞} {F : GraphTest n ℓ} (hF : supported P Q δ R K L b u F) :
    jointMean P Q F ≤ u * ENNReal.ofReal
      (graphCost δ R K L M * exp (exponent n S ρ A K b)) := by
  by_cases ht : u = ⊤
  · have hp := mul_pos (graphCost_pos h.pos h.lower R K L) (exp_pos (exponent n S ρ A K b))
    rw [ht,ENNReal.top_mul (ENNReal.ofReal_pos.mpr hp).ne']
    exact le_top
  apply jointMean_le
  intro d hd x z
  by_cases hw : window P d δ R K L x z
  · have hu : u * ENNReal.ofReal (ratioCost δ R K L)^2 ≠ ⊤ :=
      ENNReal.mul_ne_top ht (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    refine (post_ratio hu (weighted_restrict h hF d x z)).trans
      ((mul_le_mul_right (h.restricted hd hw b) _).trans_eq ?_)
    have hp : 0 ≤ ratioCost δ R K L := (exp_pos _).le
    rw [graphCost,mul_assoc,mul_assoc (ratioCost _ _ _ _ ^2),
      ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow hp]
  · exact post_bound Q d fun j t => by
      rw [weighted_vanish h hF (fun hh => hw hh.1)]
      exact zero_le

end GraphClustering.Reference
end
