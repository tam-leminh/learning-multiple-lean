module

public import SpikeEvent

/-! Transfer the simultaneous noise bound to arbitrary random matrices and signal vectors independent of both Gaussian draws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {B ν A T s₀ L η δ ε : ℝ}

structure Tuning (ν A T s₀ : ℝ) : Prop where
  strength : 0 < ν
  signal : 0 < A
  second : 0 < T
  threshold : √T < ν*A
  low : 1/(ν*A) < s₀
  high : s₀ < 1/√T

theorem tuning_exists (hν : 0 < ν) (hA : 0 < A) (hT : 0 < T) (hm : √T < ν*A) :
    ∃ s₀, Tuning ν A T s₀ := by
  obtain ⟨s₀,hl,hh⟩ := exists_between (one_div_lt_one_div_of_lt (by positivity) hm)
  exact ⟨s₀,hν,hA,hT,hm,hl,hh⟩

/-- A top right singular vector. Scaling the operator by n⁻¹ᐟ² leaves
the defining norm equality unchanged. -/
def Top (s₀ : ℝ) (K : Op n) (Y : Rect n p) (u : E p) :=
  ‖u‖ = 1 ∧ ‖objective s₀ K Y u‖ = ‖objective s₀ K Y‖

theorem top_iff (s₀ : ℝ) (K : Op n) (Y : Rect n p) (u : E p) (hn : 0 < n) :
    Top s₀ K Y u ↔ ‖u‖ = 1 ∧
      let D := ((positive K).J (√((p:ℝ)/n)*s₀)).comp Y
      ‖D u‖ = ‖D‖ := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf : ‖(√(n:ℝ))⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr (by positivity)
  simp only [Top,objective,aspectRoot,Spectrum.weighted,smul_apply,norm_smul,mul_right_inj' hf]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The matrix and signal may have arbitrary dependence on one another.
Their pair is independent of the two independent Gaussian draws. -/
structure Law (μ : Measure Ω) (K : Ω → Op n) (x : Ω → E n)
    (w : Ω → E p) (Z : Ω → Rect n p) : Prop where
  mK : Measurable K
  mx : Measurable x
  mw : Measurable w
  mZ : Measurable Z
  column : μ.map w = stdGaussian (E p)
  matrix : μ.map Z = noise (Fin n) (Fin p)
  independent : IndepFun w Z μ
  joint : IndepFun (fun ω => (K ω,x ω)) (fun ω => (w ω,Z ω)) μ

namespace Law

variable {μ : Measure Ω} {K : Ω → Op n} {x : Ω → E n}
variable {w : Ω → E p} {Z : Ω → Rect n p}

theorem sample_measurable (h : Law μ K x w Z) :
    Measurable (fun ω => ((K ω,x ω),w ω,Z ω)) :=
  (h.mK.prodMk h.mx).prodMk (h.mw.prodMk h.mZ)

variable [IsProbabilityMeasure μ]

theorem product (h : Law μ K x w Z) :
    μ.map (fun ω => ((K ω,x ω),w ω,Z ω)) =
      (μ.map (fun ω => (K ω,x ω))).prod ((stdGaussian (E p)).prod (iid n p)) := by
  rw [IndepFun.map_prod_eq_prod_map_map (h.mK.prodMk h.mx).aemeasurable
    (h.mw.prodMk h.mZ).aemeasurable h.joint,
    IndepFun.map_prod_eq_prod_map_map h.mw.aemeasurable h.mZ.aemeasurable h.independent,
    h.column,h.matrix]

theorem prob_transfer (h : Law μ K x w Z) (hs : 0 < s₀)
    (hbound : ∀ (ν' : Measure (Input n)) [IsProbabilityMeasure ν'],
      (ν'.prod ((stdGaussian (E p)).prod (iid n p))).real (event B ν A T s₀ L η δ)ᶜ ≤
        ν'.real {a | ¬ Controlled B A T η a} + (ε+ε)) :
    μ.real {ω | ((K ω,x ω),w ω,Z ω) ∉ event B ν A T s₀ L η δ} ≤
      μ.real {ω | ¬ Controlled B A T η (K ω,x ω)} + (ε+ε) := by
  let f := fun ω => (K ω,x ω)
  have hf : Measurable f := h.mK.prodMk h.mx
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have he := hbound (μ.map f)
  have hm := (event_measurable n p B ν A T L η δ hs).compl
  have hc : MeasurableSet {a : Input n | ¬ Controlled B A T η a} :=
    (controlled_measurable n B A T η).compl
  unfold f at he
  rw [← h.product,measureReal_def,measureReal_def,Measure.map_apply h.sample_measurable hm,
    Measure.map_apply (h.mK.prodMk h.mx) hc] at he
  exact he

end Law

end GraphClustering.Spike
end
