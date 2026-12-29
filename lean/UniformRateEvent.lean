module

public import UniformRateProbability
public import UniformRateProgram

/-! On one measurable event the program using positive arithmetic
approximations returns the same path matrix at every interaction as the
finite-bit procedure using the exact Poisson weights. This transfers
all four estimates including data-dependent choices of the endpoints. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformWalk.Rate

open Degree LocalLaw PairTest MeasureTheory
open Path.Raw (Point Words rawLaw wordLaw drawBits)
variable {ℓ n j k a b : ℕ} [NeZero ℓ] {δ R B₁ B₂ G d D c M F : ℝ}
    {P : Population ℓ}

def Success (j k : ℕ) (P : Population ℓ) (n : ℕ) (B₁ B₂ G d D c M F : ℝ) : Prop :=
  let L := Path.Basis.walkCutoff n B₂
  let A := generate ℓ n j k L
  IsProbabilityMeasure (rawLaw P n) ∧
  ∃ E : Set ((Point n ℓ × Words n j) × GraphRandom.Code n B₂ k),
    MeasurableSet E ∧
    1 - F * (n:ℝ)^(-M) ≤ (((rawLaw P n).prod (wordLaw n j)).prod
      (GraphRandom.one n B₂ k)).real E ∧
    ∀ w ∈ E,
      let g := w.1.1.2.1
      let z := w.1.2
      let v := Path.Raw.generate (fun _ => P.η) w.1
      draw P.η g z = drawBits P.η g z ∧
      (∀ t, A.run P.η g t z w.2 =
        Path.Color.approximate (Path.Raw.data (fun _ => P.η) g z)
          (Path.Color.bitDraws w.2) t) ∧
      Path.Approx.Bounds P (fun _ => P.η) B₁ B₂ G d D c v w.2

set_option maxHeartbeats 600000 in
theorem transfer (hδ : 0 < δ) (hη : InBox δ R P.η) (hn : 0 < n)
    (hR : R < (n:ℝ)) (hj : 0 < j) (hM : M+1 ≤ (j:ℝ))
    (ha : Implements n j k (Path.Basis.walkCutoff n B₂) a b B₂ P.η)
    (h : Path.Raw.Success j k P (fun _ => P.η) n B₁ B₂ G d D c M F) :
    Success j k P n B₁ B₂ G d D c M (F + penalty ℓ R) := by
  obtain ⟨hp,E,hE,hprob,hgood⟩ := h
  let μ := (rawLaw P n).prod (wordLaw n j)
  let ν := GraphRandom.one n B₂ k
  let B := (failure (n := n) (j := j) P.η) ×ˢ (Set.univ : Set (GraphRandom.Code n B₂ k))
  have hb : MeasurableSet B := (measurable_failure P.η).prod MeasurableSet.univ
  have herr : (μ.prod ν).real B ≤ penalty ℓ R * (n:ℝ)^(-M) := by
    unfold B
    rw [measureReal_prod_prod,probReal_univ,mul_one]
    exact graph_error hδ hη hn hR hj hM (rawLaw P n)
  refine ⟨hp,E \ B,hE.diff hb,?_,?_⟩
  · have hs : E ⊆ (E \ B) ∪ B := fun x hx => by
      by_cases h : x ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hx,h⟩
    have he := hprob.trans ((measureReal_mono hs).trans (measureReal_union_le _ _))
    rw [add_mul,← sub_sub]
    exact sub_le_iff_le_add.mpr (he.trans (add_le_add_right herr _))
  · intro w hw g z v
    have he : draw P.η g z = drawBits P.η g z :=
      not_ne_iff.mp fun hne => hw.2 ⟨hne,Set.mem_univ _⟩
    refine ⟨he,fun t => ?_,hgood w hw.1⟩
    rw [ha.output,he]
    rfl

end GraphClustering.UniformWalk.Rate
end
