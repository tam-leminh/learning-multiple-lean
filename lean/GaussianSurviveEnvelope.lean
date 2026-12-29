module

public import GaussianSurviveProduct

/-! An exponential dependence on a common threshold passes through
independent products and Gaussian shifts. These estimates also cover
negative thresholds. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GaussianSurvive

open Real MeasureTheory ProbabilityTheory GaussianOrder
open scoped Topology NNReal ENNReal Classical ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ι → ℝ} {R : ι → ι → ℝ} {k r : ℝ}


def Envelope (P : Measure Ω) (X : Ω → ι → ℝ) (k r : ℝ) : Prop :=
  ∀ y : ℝ, P.real {ω | ∀ i, X ω i ≤ y} ≤ k * exp (r*y)

omit [Fintype ι] in
theorem Envelope.pair_bound [IsProbabilityMeasure P] (h : Envelope P X k r) :
    Envelope (P.prod P) (pair X) (k^2) (2*r) := by
  intro y
  let S := {ω | ∀ i, X ω i ≤ y}
  have he : {ω | ∀ i, pair X ω i ≤ y} = S ×ˢ S := by
    ext ω
    exact ⟨fun h => ⟨fun i => h (true,i),fun i => h (false,i)⟩,
      fun h i => by rcases i with ⟨b,i⟩; cases b; exact h.2 i; exact h.1 i⟩
  rw [he,measureReal_prod_prod,← sq, mul_assoc, two_mul, exp_add,← sq,← mul_pow]
  exact pow_le_pow_left₀ measureReal_nonneg (h y) _

theorem event_meas (hm : Measurable X) (y : ℝ) :
    MeasurableSet {ω | ∀ i, X ω i ≤ y} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply i).comp hm) measurable_const

theorem Envelope.shift_bound (h : Envelope P X k r) (hx : Centered P X R) (t : ℝ≥0) :
    Envelope ((gaussianReal 0 t).prod P) (shift X) (k * exp (t*r^2/2)) r := by
  let _ := hx.gauss.isProbabilityMeasure
  intro y
  let S := {z | ∀ i, shift X z i ≤ y}
  have hs : MeasurableSet S := event_meas (hx.shift_law t).meas y
  let G := gaussianReal 0 t
  have hi : Integrable (S.indicator 1 : ℝ × Ω → ℝ) (G.prod P) :=
    (integrable_const _).indicator hs
  rw [← integral_indicator_one hs, integral_prod _ hi]
  have hm : (∫ x : ℝ, exp (-r*x) ∂G) = exp (t*r^2/2) := by
    change mgf id (gaussianReal 0 t) (-r) = _
    simp only [mgf_id_gaussianReal,zero_mul,zero_add,neg_sq]
  have hf : Integrable (fun x : ℝ => k * exp (r*y) * exp (-r*x)) G :=
    (integrable_exp_mul_gaussianReal _).const_mul _
  refine (integral_mono hi.integral_prod_left hf ?_).trans_eq ?_
  · intro x
    have he : (fun ω => S.indicator (1 : ℝ × Ω → ℝ) (x,ω)) =
        {ω | ∀ i, X ω i ≤ y-x}.indicator 1 := by
      ext ω
      have he' : (x,ω) ∈ S ↔ ∀ i, X ω i ≤ y-x := by
        simp only [S,Set.mem_ofPred_eq,shift,le_sub_iff_add_le']
      simp only [Set.indicator,he',Set.mem_ofPred_eq,Pi.one_apply]
    change (∫ ω, S.indicator (1 : ℝ × Ω → ℝ) (x,ω) ∂P) ≤ k * exp (r*y) * exp (-r*x)
    rw [he,integral_indicator_one (event_meas hx.meas _),mul_assoc,← exp_add]
    exact (h (y-x)).trans_eq (by congr 2; ring)
  · rw [integral_const_mul, hm, mul_right_comm]

end GraphClustering.GaussianSurvive
end
