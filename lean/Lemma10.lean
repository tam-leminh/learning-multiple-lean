module

public import ReflectionAngle
public import ReflectionContinuous

/-! Lemma 10. The comparison of the two Brownian maxima at a fixed split. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


theorem early_probability (h : IsBrownianReal W P) (hs : 0 < s) (hs' : s < 1) :
    P.real {ω | before W s ω > after W s 1 ω} = (2/π)*arcsin √(s:ℝ) := by
  have he := (centered_maxima h hs hs').measureReal_eq (p := fun z => z.2 < z.1)
    (measurableSet_lt measurable_snd measurable_fst)
  simpa only [sub_lt_sub_iff_right] using he.trans (compare_normal hs'.le)

/-- Lemma 10. The difference has a continuous CDF. In particular the two
maxima almost surely differ. The two closed intervals share the split point. -/
theorem lemma10 (h : IsBrownianReal W P) (hs : 0 < s) (hs' : s < 1) :
    Continuous (fun a : ℝ => P.real {ω | before W s ω - after W s 1 ω ≤ a}) ∧
    (∀ a : ℝ, P {ω | before W s ω - after W s 1 ω = a} = 0) ∧
    P.real {ω | before W s ω > after W s 1 ω} = (2/π)*arcsin √(s:ℝ) :=
  ⟨difference_continuous h hs hs',no_atom h hs hs',early_probability h hs hs'⟩

end GraphClustering.Reflection
end
