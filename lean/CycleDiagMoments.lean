module

public import CycleDiagResidual
public import CycleDiagMasks
public import CycleDiagSubsets
public import CycleMultiTails

/-! Even moments after the signed removal of all complete pairs. -/

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

open Multi

variable {M j : ℕ} {C D L v H : ℝ} {I σ ι κ : Type}
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]

/-- Equation (57) under the finite smallness condition. -/
theorem Estimate.mixed (he : Estimate C D) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (A : Coordinate ι κ) (hL : 1 ≤ L) (har : Aspect ι κ C) (hA : Bounds M C L A)
    (hj : 0 < j) (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * ((2*j:ℕ):ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2) :
    (∫ z, |A.centered M z - weightedScore M A.c A.H (noiseMatrix z)|^(2*j)
      ∂noise (ι × κ)) ≤ 2 * (D * ((2*j:ℕ):ℝ)^5 * cycleError M (Fintype.card ι) L)^j := by
  have hm := he.labels hC hD (Fin (2*j)) (fun _ : Unit => A) (fun _ => ())
    (fun _ => 1) true hL har (fun _ => hA) (by simp; omega)
    (by simp) ha hs (by simpa using hC)
  rw [Fintype.card_fin, show (2*j+1)/2 = j by omega] at hm
  have h1 : (1:ℝ) ≤ ((2*j:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*j by omega)
  have hu := (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ h1)).trans hm
  have hp := even_power j M (fun _ : Unit => A) (fun _ => ()) (fun _ => 1) true
  rw [wickSum_mixed] at hp
  let _ : IsProbabilityMeasure (noise (ι × κ)) := by unfold noise; infer_instance
  have hf : AEMeasurable (fun z => A.centered M z -
      weightedScore M A.c A.H (noiseMatrix z)) (noise (ι × κ)) := by
    have he := (memLp_weightedScore M A.c A.H A.offset).aemeasurable
    have h0 := (memLp_weightedScore M A.c A.H (0 : Matrix ι κ ℝ)).aemeasurable
    simp only [add_zero] at h0
    exact (he.sub (aemeasurable_const (b := weightedMean M A.c A.level))).sub h0
  have hi := integral_comp_eval (μ := fun _ : Unit => noise (ι × κ)) (i := ())
    (f := fun z => |A.centered M z - weightedScore M A.c A.H (noiseMatrix z)|^(2*j))
    (by simpa only [Real.norm_eq_abs] using (hf.norm.pow_const (2*j)).aestronglyMeasurable)
  rw [← hi]
  simpa [jointScore,centeredScore] using hp.le.trans ((le_abs_self _).trans hu)

variable [Fintype I] [Fintype σ] [DecidableEq σ]

/-- The signed variance appears in the leading Gaussian moment even
when two coordinates cancel or share their noise. -/
theorem Estimate.moments (he : Estimate C D) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (A : I → Coordinate ι κ) (s : I → σ) (b : I → ℝ)
    (hL : 1 ≤ L) (har : Aspect ι κ C) (hA : ∀ i, Bounds M C L (A i))
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * H^5 * cycleError M (Fintype.card ι) L ≤ 1/2)
    (hb : ∑ i, |b i| ≤ C) (hv : max 1 (comparisonVar M A s b) ≤ v) :
    ScoreMomentEstimate (Measure.pi (fun _ : σ => noise (ι × κ)))
      (signedSum M A s b) H v (8 * D) (cycleError M (Fintype.card ι) L) := by
  intro j hj hjH
  have ha' : 0 ≤ cycleError M (Fintype.card ι) L := by unfold cycleError; positivity
  have hr : D * ((2*j:ℕ):ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2 := by
    apply le_trans _ hs
    push_cast
    gcongr
  have hq := comparisonVar_nonneg M A s b
  have hv' : 1 ≤ v := (max_le_iff.mp hv).1
  have hp : 0 ≤ paired v j := by unfold paired; positivity
  have hw (u : ℕ) : |removed (comparisonVar M A s b) (2*j) u| ≤ paired v j := by
    unfold removed
    split
    · rw [abs_of_nonneg (by unfold paired; positivity)]
      exact paired_bound hq hv (by omega)
    · rw [abs_zero]
      exact hp
  have ht := subsets_weighted (by omega : 1 ≤ 2*j) (by positivity) hr
    (fun S => labelled S M false A s b)
    (fun S hS => by
      simpa only [Fintype.card_coe] using he.labels hC hD S A s b false hL har hA
        (by simpa using card_pos.mpr hS) (by simpa using card_le_univ S) ha hr hb)
    hp (fun S => removed (comparisonVar M A s b) (2*j) S.card) (fun _ _ => hw _)
  constructor
  · simp only [(show Even (2*j) from ⟨j, two_mul j⟩).pow_abs]
    simpa only [jointScore, signedSum, centeredScore, Bool.false_eq_true, ite_false, sub_zero]
      using integrable_power (2*j) M A s b false
  · have hi := even_power j M A s b false
    rw [wickSum_residual] at hi
    simp only [jointScore, centeredScore, Bool.false_eq_true, ite_false, sub_zero] at hi
    refine hi.le.trans ((add_le_add ((le_abs_self _).trans (hw 0))
      ((le_abs_self _).trans ht)).trans_eq ?_)
    unfold paired
    push_cast
    ring

end
end GraphClustering.Cycle.Diag
