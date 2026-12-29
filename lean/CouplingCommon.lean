module

public import CycleSmooth
public import Mathlib.MeasureTheory.Measure.Sub
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! Split two probability measures into a common part and two residuals of equal mass. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
variable {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]


theorem tv_bound (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set α} (hs : MeasurableSet S) :
    ν.real S - μ.real S ≤ eventTV μ ν := by
  have hb : BddAbove (Set.range (fun s : {s : Set α // MeasurableSet s} =>
      |μ.real s.val - ν.real s.val|)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨s,rfl⟩
    have h1 (P : Measure α) [IsProbabilityMeasure P] : P.real s.val ≤ 1 := by
      simpa [measureReal_def] using measureReal_mono (μ := P) (Set.subset_univ s.val)
    rw [abs_le]
    constructor <;> linarith [h1 μ,h1 ν,measureReal_nonneg (μ := μ) (s := s.val),
      measureReal_nonneg (μ := ν) (s := s.val)]
  have h := le_ciSup hb (⟨S,hs⟩ : {s : Set α // MeasurableSet s})
  exact (le_abs_self _).trans ((abs_sub_comm _ _).le.trans h)

theorem common (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ∃ ρ : Measure α, ρ ≤ μ ∧ ρ ≤ ν ∧ 1 - ρ.real Set.univ ≤ eventTV μ ν := by
  obtain ⟨S,h⟩ := exists_isHahnDecomposition μ ν
  let ρ := μ.restrict S + ν.restrict Sᶜ
  have ha : ρ ≤ μ := (add_le_add le_rfl h.ge_on_compl).trans_eq
    (Measure.restrict_add_restrict_compl h.measurableSet)
  have hb : ρ ≤ ν := (add_le_add h.le_on le_rfl).trans_eq
    (Measure.restrict_add_restrict_compl h.measurableSet)
  refine ⟨ρ,ha,hb,?_⟩
  have hm : ρ.real Set.univ = μ.real S + ν.real Sᶜ := by
    unfold ρ
    rw [measureReal_def,add_apply,Measure.restrict_apply_univ,
      Measure.restrict_apply_univ,ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  rw [hm,measureReal_compl h.measurableSet,measureReal_def ν Set.univ,measure_univ,ENNReal.toReal_one]
  linarith only [tv_bound μ ν h.measurableSet]

structure Joint (μ : Measure α) (ν : Measure β) (ρ : Measure (α × β)) : Prop where
  left : ρ.fst = μ
  right : ρ.snd = ν

theorem Joint.prob {ρ : Measure (α × β)} {ν : Measure β} (h : Joint μ ν ρ) :
    IsProbabilityMeasure ρ := by
  exact ⟨by rw [← Measure.fst_univ,h.left,measure_univ]⟩

theorem fill (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (he : μ Set.univ = ν Set.univ) :
    ∃ ρ, Joint μ ν ρ := by
  by_cases hm : μ Set.univ = 0
  · have hμ := Measure.measure_univ_eq_zero.mp hm
    have hν := Measure.measure_univ_eq_zero.mp (he.symm.trans hm)
    subst μ ν
    exact ⟨0,by simp [Measure.fst],by simp [Measure.snd]⟩
  refine ⟨(μ Set.univ)⁻¹ • μ.prod ν,?_,?_⟩
  · ext s hs
    rw [Measure.fst_apply hs,smul_apply,smul_eq_mul,
      show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) by ext; simp,Measure.prod_prod,← he,
      mul_comm (μ s),← mul_assoc,ENNReal.inv_mul_cancel hm (measure_ne_top _ _),one_mul]
  · ext s hs
    rw [Measure.snd_apply hs,smul_apply,smul_eq_mul,
      show Prod.snd ⁻¹' s = (Set.univ : Set α) ×ˢ s by ext; simp,Measure.prod_prod,
      ← mul_assoc,ENNReal.inv_mul_cancel hm (measure_ne_top _ _),one_mul]

end GraphClustering.Coupling
end
