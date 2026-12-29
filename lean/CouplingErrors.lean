module

public import CouplingSmooth

/-! A single coupling for all positive thresholds. Control both scores on the same event. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {I : Type} [Fintype I] {η u : ℝ}
variable {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
variable {F F₀ : α → I → ℝ} {G : β → I → ℝ}
variable {ρ : Measure (Pair α I × Pair β I)}


def mixed (F F₀ : α → I → ℝ) (u : ℝ) := {x | ∃ i, u/3 < |F x i - F₀ x i|}

def discrepancy (F F₀ : α → I → ℝ) (G : β → I → ℝ) (u : ℝ) :=
  {z : α × β | ∃ i, u < max |F z.1 i - G z.2 i| |F₀ z.1 i - G z.2 i|}

theorem mixed_meas (hF : Measurable F) (h₀ : Measurable F₀) (u : ℝ) :
    MeasurableSet (mixed F F₀ u) := by
  unfold mixed
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_lt measurable_const ?_
  exact continuous_abs.measurable.comp (((measurable_pi_apply i).comp hF).sub
    ((measurable_pi_apply i).comp h₀))

theorem discrepancy_meas (hF : Measurable F) (h₀ : Measurable F₀) (hG : Measurable G)
    (u : ℝ) : MeasurableSet (discrepancy F F₀ G u) := by
  unfold discrepancy
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => measurableSet_lt measurable_const ?_
  fun_prop

omit [Fintype I] [MeasurableSpace α] [MeasurableSpace β] in
theorem triangle (hη : 0 < η) (hu : 0 < u) :
    project ⁻¹' discrepancy F F₀ G u ⊆
    ((differ (perturb F₀ η) (perturb G η) ∪ {z | large η u z.1.2}) ∪
      {z | large η u z.2.2}) ∪ {z | z.1.1 ∈ mixed F F₀ u} := by
  rintro ⟨⟨x,a⟩,y,b⟩ ⟨i,hi⟩
  by_contra hn
  simp only [Set.mem_union,Set.mem_ofPred_eq,differ,not_or,ne_eq,not_not,
    mixed,large,not_exists,not_lt] at hn
  obtain ⟨⟨⟨he,ha⟩,hb⟩,hm⟩ := hn
  have hh : F₀ x i + η*a i = G y i + η*b i := congrFun he i
  have aux (r : ℝ) (hr : |r| ≤ u/(3*η)) : |η*r| ≤ u/3 := by
    rw [abs_mul,abs_of_pos hη]
    linarith [(le_div_iff₀ (by positivity : 0 < 3*η)).mp hr]
  have hl := abs_le.mp (aux _ (ha i))
  have hr := abs_le.mp (aux _ (hb i))
  have hd : |F x i - F₀ x i| ≤ u/3 := hm i
  apply (not_lt.mpr (show max |F x i-G y i| |F₀ x i-G y i| ≤ u from ?_)) hi
  rw [max_le_iff,abs_le,abs_le]
  constructor <;> constructor <;> linarith [(abs_le.mp hd).1,(abs_le.mp hd).2]

theorem Smooth.error (h : Smooth μ ν F₀ G η ρ) (hF : Measurable F) (h₀ : Measurable F₀)
    (hG : Measurable G) (hη : 0 < η) (hu : 0 < u) :
    (ρ.map project).real (discrepancy F F₀ G u) ≤
    eventTV (smoothLaw (μ.map F₀) η) (smoothLaw (ν.map G) η) +
      4 * Fintype.card I * exp (-(u^2)/(18*η^2)) + μ.real (mixed F F₀ u) := by
  let _ := h.joint.prob
  have ha := (h.left_noise.measureReal_eq (large_meas I η u)).le.trans (perturbation I hη hu)
  have hb := (h.right_noise.measureReal_eq (large_meas I η u)).le.trans (perturbation I hη hu)
  have hm := h.first.measureReal_eq (p := fun x => x ∈ mixed F F₀ u) (mixed_meas hF h₀ u)
  rw [measureReal_def,Measure.map_apply proj_meas (discrepancy_meas hF h₀ hG u),
    ← measureReal_def]
  refine (measureReal_mono (triangle hη hu)).trans ((measureReal_union_le _ _).trans ?_)
  refine add_le_add ?_ hm.le
  refine (measureReal_union_le _ _).trans ((add_le_add
    ((measureReal_union_le _ _).trans (add_le_add h.mismatch ha)) hb).trans_eq ?_)
  ring

theorem smoothed_coupling [StandardBorelSpace α] [Nonempty α] [StandardBorelSpace β] [Nonempty β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (hF : Measurable F) (h₀ : Measurable F₀) (hG : Measurable G) (hη : 0 < η) :
    ∃ ρ, Joint μ ν ρ ∧ ∀ u : ℝ, 0 < u →
      ρ.real (discrepancy F F₀ G u) ≤
      eventTV (smoothLaw (μ.map F₀) η) (smoothLaw (ν.map G) η) +
        4 * Fintype.card I * exp (-(u^2)/(18*η^2)) + μ.real (mixed F F₀ u) := by
  obtain ⟨ρ,h⟩ := smooth_exists μ ν h₀ hG η
  exact ⟨_,h.unperturbed,fun _ hu => h.error hF h₀ hG hη hu⟩

end GraphClustering.Coupling
end
