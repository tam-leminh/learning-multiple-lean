module

public import FewPopulation

/-! Strong measurability of the normalized profile, with all degree and path coordinates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem mraw (η : Param ℓ) (v : Coord) :
    Continuous fun e : Triple ℓ => Degree.raw η e v := by
  rcases v with k | ⟨j',k,k'⟩ <;> simp only [Degree.raw,Degree.avg] <;> fun_prop

theorem mvector [NeZero ℓ] (h : Region P a u U z r K)
    (hr : ∀ x, Reference.Range (h.pop l x) δ T) :
    StronglyMeasurable fun x => profileVector (h.pop l x) := by
  have he (x : Point i j g) (v : Coord) :
      profileVector (h.pop l x) v = Degree.raw P.η (h.pop l x).triple v := by
    obtain ⟨d,hd,hp⟩ := (hr x).box
    rw [profileVector,Path.vector_triple hd hp (sub_lt_self _ (hr x).pos) (hr x).admissible]
    rfl
  have hcoord (v : Coord) : Measurable fun x => profileVector (h.pop l x) v := by
    simp_rw [he]
    exact (mraw P.η v).measurable.comp (mtriple h l)
  have hs (v : Coord) : StronglyMeasurable (fun x =>
      lp.single (E := fun _ : Coord => ℝ) 2 v (profileVector (h.pop l x) v)) :=
    (lp.singleContinuousLinearMap ℝ (fun _ : Coord => ℝ) 2 v).continuous.comp_stronglyMeasurable
      (hcoord v).stronglyMeasurable
  convert StronglyMeasurable.tsum (L := SummationFilter.unconditional Coord) hs using 1
  funext x
  exact (lp.hasSum_single (by norm_num : (2:ℝ≥0∞) ≠ ⊤) (profileVector (h.pop l x))).tsum_eq.symm

theorem mprofile [NeZero ℓ] (h : Region P a u U z r K)
    (hr : ∀ x, Reference.Range (h.pop l x) δ T) :
    StronglyMeasurable fun x => Path.profile (profileVector (h.pop l x)) := by
  have hm := mvector h hr
  exact hm.norm.measurable.inv.stronglyMeasurable.smul hm

end GraphClustering.Few
end
