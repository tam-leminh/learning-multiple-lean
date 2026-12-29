module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Basic

/-!
Appendix R, Lean Lemma 24. Conditional expectations of functions of two
independent draws can be evaluated by integrating out the second draw.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set

namespace GraphClustering

/-- Integrating the second independent variable gives a version of the
conditional expectation given the first, even for laws with atoms. -/
theorem loading_condExp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V W : Ω → ℝ} (hV : Measurable V) (hW : Measurable W)
    (hi : IndepFun V W P) {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hint : Integrable f ((P.map V).prod (P.map W))) :
    P[fun ω => f (V ω, W ω) | MeasurableSpace.comap V inferInstance] =ᵐ[P]
      fun ω => ∫ y, f (V ω, y) ∂(P.map W) := by
  have law := hi.map_prod_eq_prod_map_map hV.aemeasurable hW.aemeasurable
  have hpair : Integrable f (P.map (fun ω => (V ω, W ω))) := law.symm ▸ hint
  have hG : StronglyMeasurable (fun x => ∫ y, f (x, y) ∂(P.map W)) :=
    hf.stronglyMeasurable.integral_prod_right'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hV.comap_le
    (hpair.comp_measurable (hV.prodMk hW)) (fun _ _ _ =>
      (hint.integral_prod_left.comp_measurable hV).integrableOn) ?_ ?_).symm
  · rintro _ ⟨s, hs, rfl⟩ _
    have h := setIntegral_map (hs.prod MeasurableSet.univ) hpair.1
      (hV.aemeasurable.prodMk hW.aemeasurable)
    rw [law, setIntegral_prod f hint.integrableOn, Measure.restrict_univ,
      mk_preimage_prod, preimage_univ, inter_univ] at h
    exact (setIntegral_map hs hG.aestronglyMeasurable hV.aemeasurable).symm.trans h
  · exact (hG.comp_measurable (Measurable.of_comap_le le_rfl)).aestronglyMeasurable

end GraphClustering
