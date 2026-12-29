module

public import CycleDiagEstimate
public import CycleDiagBias
public import CycleDiagGamma
public import CycleGammaTV

/-! Appendix P. Applying the residual mass estimate at a common cutoff
of four traces controls both the covariance bias and the variance of Γ.
Together these imply the smoothed total variation estimate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Finset MeasureTheory
open scoped Classical

variable {ι κ I σ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {C D L : ℝ} {M : ℕ}

omit [DecidableEq κ] in
theorem Bounds.zeroOffset {A : Coordinate ι κ} (h : Bounds M C L A) (hC : 1 ≤ C) :
    Bounds M C L (Multi.zeroOffset A) := by
  refine ⟨h.tr2, h.tr4, zero_le_one.trans hC, h.x, h.u, h.hx, ?_, h.coef⟩
  simpa [Coordinate.level, Multi.zeroOffset, signal] using hC

variable [Nonempty ι] [Nonempty κ]

theorem Estimate.incomplete_bound (he : Estimate C D) (hC : 1 ≤ C)
    (A B : Coordinate ι κ) (hL : 1 ≤ L) (har : Aspect ι κ C)
    (hA : Bounds M C L A) (hB : Bounds M C L B)
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * (4:ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2) :
    |∑ k ∈ Icc 3 M, incompleteTerm κ A.c B.c A.H B.H k| ≤
      2 * (D * 4^5 * cycleError M (Fintype.card ι) L) := by
  let B₂ (i : Bool) := if i then Multi.zeroOffset B else Multi.zeroOffset A
  have h₂ : ∀ i, Bounds M C L (B₂ i) := by
    rintro (_|_)
    · exact hA.zeroOffset hC
    · exact hB.zeroOffset hC
  rw [incomplete_eq]
  refine (total_le_mass M false B₂ (fun _ => ())).trans ?_
  simpa only [Fintype.card_bool, show (2+1)/2 = 1 from rfl, pow_one, Nat.cast_ofNat] using
    he.mass_bound (h := 4) hC B₂ false hL har h₂ (by decide) (by decide) ha
      (by simpa only [Nat.cast_ofNat] using hs)

variable [Fintype σ] [DecidableEq σ]

omit [Nonempty ι] [Nonempty κ] in
theorem fourTrace_le_mass (M : ℕ) (A : I → Coordinate ι κ) (s : I → σ) (i j : I) :
    Gamma.fourTraceSum M A s i j ≤ mass M false (gammaData A i j) := by
  rw [fourTraceSum_diagrams, mass]
  refine sum_le_sum fun k _ => sum_le_sum fun f _ => ?_
  split_ifs with h h' h'
  · refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (gammaWeight_abs_le k f)
  · exact (h' ⟨h.1,h.2.2⟩).elim
  · exact abs_nonneg _
  · exact le_rfl

theorem Estimate.fourTrace_bound (he : Estimate C D) (hC : 1 ≤ C)
    (A : I → Coordinate ι κ) (s : I → σ) (i j : I)
    (hL : 1 ≤ L) (har : Aspect ι κ C) (hA : ∀ i, Bounds M C L (A i))
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * (4:ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2) :
    Gamma.fourTraceSum M A s i j ≤
      2 * (D * 4^5 * cycleError M (Fintype.card ι) L)^2 := by
  have h₄ : ∀ r, Bounds M C L (gammaData A i j r) := by
    intro r
    fin_cases r
    · exact (hA i).zeroOffset hC
    · exact (hA j).zeroOffset hC
    · exact (hA i).zeroOffset hC
    · exact (hA j).zeroOffset hC
  refine (fourTrace_le_mass M A s i j).trans ?_
  simpa only [Fintype.card_fin, show (4+1)/2 = 2 from rfl, Nat.cast_ofNat] using
    he.mass_bound (h := 4) hC (gammaData A i j) false hL har h₄ (by decide) (by decide) ha
      (by simpa only [Nat.cast_ofNat] using hs)

variable [Fintype I] [DecidableEq I]

theorem Estimate.smooth_tv (he : Estimate C D) (hC : 1 ≤ C) (hD : 0 ≤ D)
    (A : I → Coordinate ι κ) (s : I → σ)
    (hL : 1 ≤ L) (har : Aspect ι κ C) (hA : ∀ i, Bounds M C L (A i))
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : D * (4:ℝ)^5 * cycleError M (Fintype.card ι) L ≤ 1/2)
    {η : ℝ} (hη : 0 < η) :
    eventTV (smoothLaw ((noise (σ × ι × κ)).map (pureScore M A s)) η)
      (smoothLaw ((noise (comparisonIndex ι σ M)).map (comparisonGaussian M A s)) η) ≤
      (4 * D * 4^5 * cycleError M (Fintype.card ι) L) * (Fintype.card I : ℝ)^2 / η^2 := by
  let x := D * (4:ℝ)^5 * cycleError M (Fintype.card ι) L
  have hx : 0 ≤ x := by unfold x cycleError; positivity
  have htv := pureScore_smooth_tv_of_sums M A s (b := 2*x) (v := 2*x^2) (by positivity)
    (fun i j _ => he.incomplete_bound hC (A i) (A j) hL har (hA i) (hA j) ha hs)
    (fun i j _ => he.fourTrace_bound hC A s i j hL har hA ha hs) hη
  refine htv.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sq_nonneg _))
  have hsq : Real.sqrt (2*x^2) ≤ 2*x :=
    (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg x]⟩)
  calc
    2*x + Real.sqrt (2*x^2) ≤ 2*x + 2*x := add_le_add_right hsq _
    _ = _ := by unfold x; ring

end GraphClustering.Cycle.Diag
end
