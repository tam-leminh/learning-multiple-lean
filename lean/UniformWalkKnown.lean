module

public import UniformWalkKnownProgram
public import Lemma18Algorithm

/-! Standalone path computation when the degree law is known. -/

@[expose] public section
namespace GraphClustering.UniformWalk

open Degree LocalLaw PairTest Replicate Filter
variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d M : ℝ}

/-- The same arithmetic program works for every known law in the box.
For each fixed η the real inputs include η and its ℓ exponentials
`Known.fixed η`. Neither fitting nor computing a general exponential
from a real argument is part of this experiment. -/
theorem lemma18_bits_true_uniform (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ) :
    ∃ (j k a b : ℕ) (D c : ℝ), 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop,
      let L := Path.Basis.walkCutoff n B₂
      let A := Known.generate ℓ n j k L
      (∀ η : Param ℓ, InBox δ R η →
        Implements n j k L a b B₂ (fun _ => η)
          (A.run η (Known.fixed η)) (A.Safe η (Known.fixed η)) A.work) ∧
      ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
        Path.Raw.Success j k P (fun _ => P.η) n B₁ B₂ G d D c M (97 + ℓ) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (M+1)
  obtain ⟨k,p,D,c,hD,hc,hw⟩ :=
    Path.Approx.lemma18_algorithm_true (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ
  obtain ⟨a,b,hcost⟩ := Known.polynomial ℓ j k p
  refine ⟨j,k,a,b,D,c,hD,hc,?_⟩
  filter_upwards [hw,setup k B₂,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*R^2/δ))] with n hn hs hn' hsize
  intro L A
  refine ⟨fun η hη => ⟨hs,(bits_eq ..).symm.le.trans (Known.bits_le A),
    (Known.generate_bound ℓ j hn.1).trans (hcost n),
    fun g t z u => (Known.generate_correct hδ hη hn' g t z u).1,
    fun g t z u => (Known.generate_correct hδ hη hn' g t z u).2⟩,?_⟩
  intro P hη hτ hb hΛ
  exact Path.Raw.success_of_guarantee (P := P) (f := fun _ => P.η) hδ hη (fun _ => hη)
    hsize hn' hj.le (hn.2 P hη hτ hb hΛ)

end GraphClustering.UniformWalk
