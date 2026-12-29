module

public import PressureOriginalCombineDirect
public import PressureOriginalPoint
public import ReferenceSecond

/-! Population-level estimate on the first retained draw. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Pressure.Original

open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.PairCount GraphClustering.Empirical GraphClustering.Reference

variable {δ T K L Kₑ : ℝ}


/-- Integrating the near and far fields leaves the same leading exponent
for all laws, angles and sample dimensions. -/
theorem retained_uniform (hδ : 0 < δ) (hT : 0 < T) (hL : 0 < L)
    (he : 0 ≤ Kₑ) (hK : 0 < K) :
    ∃ A W : ℝ, 0 < A ∧ 0 < W ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {ℓ : ℕ} [NeZero ℓ] {X Y : Population ℓ} {v : Vertex n ℓ} {ρ D S M T₀ b : ℝ},
      Partners X Y δ T → Ready X Y n ρ D S δ M T₀ K → Even (size (deg v)) →
      window X (deg v) δ T₀ K L v.1.1 v.2 → Emp X v (Kₑ/√n) →
      (∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) →
      postMean Y (deg v) (retained X.η Y (deg v) (9*(K*√n)) (K/√δ)
        (marks v.1.1) (pairs (deg v)) X.τ b (root v.2)) ≤
      ENNReal.ofReal (A * exp (n*S*b^2/2 + W*(n*b^2)/√n)) := by
  obtain ⟨A,W,hA,hW,haa⟩ := postMean_direct hδ (show 0 < K/√δ by positivity) hL
    (uniformRate_pos hδ hT (max 1 (artanh (1-δ)))) (half_pos (coefficientMin_pos hδ hT))
    (fieldCost_nonneg hδ he)
  refine ⟨A,W,hA,hW,?_⟩
  filter_upwards [haa] with n ha
  intro ℓ _ X Y v ρ D S M T₀ b H h hd hw hEmp hv
  obtain ⟨δ₀,hδ₀,hX⟩ := H.left.box
  obtain ⟨hl,hl',_,_,hg,hs⟩ := hw
  obtain ⟨b₀,g,ht,hc⟩ := choose_cut h.toPairParams h.self b
  refine ha h.toPairParams hδ₀ hX H.left.admissible hg hs hl hl'
    (pairs_eq hd) ht hc (population_law H) (population_rate H _) ?_
  intro t
  rw [← h.product,h.product_eq]
  exact integrated_point H hEmp hv he h.first.pos ht.1 t

end GraphClustering.Pressure.Original
end
