module

public import PressureOriginalPostDominate
public import PressurePaperMesh

/-! Pass the two histogram estimates through the expectation over second signs and marks. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.PairCount GraphClustering.PairCount.Paper
open GraphClustering.PairCount.Original (farCenters)
open GraphClustering.Pressure.Original (postMean_fields fields_domination)
open scoped Classical ENNReal
namespace GraphClustering.Pressure.Paper

variable {n ℓ m : ℕ} {ρ b δ R : ℝ} {P Q : Population ℓ}
variable {d : Fin n → ℕ} {s : Fin n → Bool} {v : Fin n → ℝ}
variable {A S M K L ε γ b₀ h₀ : ℝ}

/-- The field integral and distant fields carry their respective histogram costs.
The clipping correction is common to both terms and is applied only once. -/
theorem postMean_le_field [NeZero ℓ] {δ₀ τ₀ B : ℝ} (h : PairParams P Q ρ A S δ M)
    (hδ : 0 < δ₀) (hη : InBox δ₀ R P.η) (he : Admissible P.η τ₀ B P.triple)
    (hg : Good P.η (given P) d v ε) (hs : BalancedSigns d s K)
    (hn : 0 < n) (hl : 0 < size d) (hL : (size d:ℝ) ≤ L*n) (hm : 2*m = size d)
    (ht : Cut (given P) (given Q) b b₀ γ)
    (hc : (given Q = given P ∧ n+3*ε ≤ n*S) ∨ b = b₀)
    (hradius : 1/√n ≤ h₀/2) :
    postMean Q d (retained P.η Q d ε K s m P.τ b v) ≤
      ENNReal.ofReal (exp (n*S*(b^2-b₀^2)/2)) *
        (ENNReal.ofReal (localCost δ K L h₀) * (ENNReal.ofReal (√n) *
          (∫⁻ h in Set.Icc (-h₀) h₀, ENNReal.ofReal (integrated (given Q) d v ρ b₀ (tanh h)))) +
         ENNReal.ofReal (farCost δ K (size d)) * ∑ h ∈ farCenters ρ (tanh (h₀/2)) (size d),
          ENNReal.ofReal (integrated (given Q) d v ρ b₀ (tanh h))) := by
  rw [← postMean_fields hδ (h.same.symm ▸ hη : InBox δ₀ R Q.η) hm h.positive.1 s b₀ v]
  apply postMean_le
  intro j t
  unfold retained
  split
  · rename_i hj
    have hp := pairing_bound hn hradius hl hL hm (stub_card d) (tag d s j)
      (balanced_of_signs hl hs hj.2) h.pos h.left h.right h.lo h.hi h.product
    exact fields_domination h.positive.1 (localCost_pos h.pos K L h₀).le
      (farCost_pos h.pos K (size d)).le hp (truncation hδ hη he ht hc s j hg hj.1)
  · exact zero_le

end GraphClustering.Pressure.Paper
end
