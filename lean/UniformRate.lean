module

public import UniformRateEvent
public import Lemma18Algorithm

/-! The path guarantee with the true weights and rates as ordinary inputs.
The algorithm needs no advice values depending on the law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformWalk

open Degree LocalLaw PairTest Replicate Filter
variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d M : ℝ}

/-- The positive approximation and the finite word draw are both
included in the probability bound. All rates and type weights may
vary in the box after the precision and polynomial have been chosen. -/
theorem lemma18_bits_rate_uniform (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ) :
    ∃ (j k a b : ℕ) (D c : ℝ), 0 < D ∧ 0 < c ∧ M+1 ≤ (j:ℝ) ∧
    ∀ᶠ n : ℕ in atTop,
      (∀ η : Param ℓ, InBox δ R η →
        Rate.Implements n j k (Path.Basis.walkCutoff n B₂) a b B₂ η) ∧
      ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
        Rate.Success j k P n B₁ B₂ G d D c M (97 + ℓ + Rate.penalty ℓ R) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (M+1)
  have hj' : 0 < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  obtain ⟨k,p,D,c,hD,hc,hw⟩ :=
    Path.Approx.lemma18_algorithm_true (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ
  obtain ⟨a,b,hcost⟩ := Rate.polynomial ℓ j k p
  refine ⟨j,k,a,b,D,c,hD,hc,hj.le,?_⟩
  filter_upwards [hw,setup k B₂,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*R^2/δ))]
    with n hn hs hn' hnR hsize
  have ha (η : Param ℓ) (hη : InBox δ R η) :=
    Rate.implements hδ hη hn' hnR hj' hn.1 hs (hcost n)
  refine ⟨ha,?_⟩
  intro P hη hτ hb hΛ
  exact Rate.transfer hδ hη hn' hnR hj' hj.le (ha P.η hη)
    (Path.Raw.success_of_guarantee (P := P) (f := fun _ => P.η)
      hδ hη (fun _ => hη) hsize hn' hj.le (hn.2 P hη hτ hb hΛ))

end GraphClustering.UniformWalk
