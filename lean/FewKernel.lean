module

public import FewMiss
public import CouplingExtend

/-! Measurable products and integration for parameterized probability laws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {U W Θ ι : Type} [MeasurableSpace Θ] [MeasurableSpace U] [MeasurableSpace W]


theorem mproduct {μ : Θ → Measure U} {ν : Θ → Measure W}
    (hu : Measurable μ) (hw : Measurable ν)
    [∀ x, IsProbabilityMeasure (μ x)] [∀ x, IsProbabilityMeasure (ν x)] :
    Measurable fun x => (μ x).prod (ν x) := by
  let K := Kernel.mk μ hu
  let S := Kernel.mk ν hw
  let _ : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩
  let _ : IsMarkovKernel S := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (ν x))⟩
  convert (Kernel.prod K S).measurable using 1
  funext x
  exact (Kernel.prod_apply K S x).symm

theorem mseries [Fintype ι] {μ : ι → Θ → Measure U}
    (h : ∀ i, Measurable (μ i)) [∀ i x, IsProbabilityMeasure (μ i x)] :
    Measurable fun x => Measure.pi (fun i => μ i x) := by
  refine Measure.measurable_of_measurable_coe _ ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => Measurable fun x => Measure.pi (fun i => μ i x) s)
    generateFrom_pi.symm isPiSystem_pi ?_ ?_ ?_ ?_
  · simp
  · rintro _ ⟨s,hs,rfl⟩
    simp only [Measure.pi_pi]
    exact measurable_fun_prod _ fun i _ =>
      (Measure.measurable_coe (show MeasurableSet (s i) from hs i (Set.mem_univ _))).comp (h i)
  · intro t ht ih
    simp only [measure_compl ht (measure_ne_top _ _),measure_univ]
    exact measurable_const.sub ih
  · intro f hdis hmeas ih
    simp only [measure_iUnion hdis hmeas]
    exact Measurable.tsum ih

theorem mintegral {μ : Θ → Measure U} [∀ x, IsProbabilityMeasure (μ x)] (hu : Measurable μ)
    {f : Θ × U → ℝ≥0∞} (hf : Measurable f) : Measurable fun x => ∫⁻ y, f (x,y) ∂μ x := by
  let K := Kernel.mk μ hu
  let _ : IsMarkovKernel K := ⟨fun x => inferInstanceAs (IsProbabilityMeasure (μ x))⟩
  exact hf.lintegral_kernel_prod_right' (κ := K)

end GraphClustering.Few
end
