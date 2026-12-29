module

public import CycleGammaTV
public import CycleGammaRegroup
public import CycleMultiGroup

/-! Conditional form of Lemma 22(iii) with the two- and four-trace
regrouping identities and pointwise counting hypotheses of Step 3. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle
noncomputable section
open Multi

variable {ρ ι κ I R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Nonempty ι] [Nonempty κ] [Fintype R] [DecidableEq R]
    [Fintype I] [DecidableEq I] {K J L : ℝ}
    (M : ℕ) (A : I → Coordinate ι κ) (s : I → R)

omit [DecidableEq ι] in
private theorem rate_nonneg (h : ℕ) (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    0 ≤ rate K J h (cycleError M (Fintype.card ι) L) := by
  unfold rate countConstant cycleError
  positivity

/-- Both regroupings here concern finite sums. The first contains no
complete pair and the second retains only linked terms. The exponents
one and two follow from b₀ = 2 and b₀ = 4 respectively. -/
theorem pureScore_smooth_tv_of_groups {η : ℝ} (hη : 0 < η)
    (hK : 0 ≤ K) (hJ : 0 ≤ J) (hL : 1 ≤ L)
    (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hs : rate K J 4 (cycleError M (Fintype.card ι) L) ≤ 1/2)
    (hm : ∀ i j, s i = s j → ∃ D : ResidualTerms ρ,
      (∑ k ∈ Icc 3 M, incompleteTerm κ (A i).c (A j).c (A i).H (A j).H k) =
        groupedResidual D M 2 (fun _ => 1) ∧
      ResidualBounds D (Fintype.card ι) M 2 2 K J L)
    (hv : ∀ i j, s i = s j → ∃ D : ResidualTerms ρ,
      Gamma.fourTraceSum M A s i j = groupedResidual D M 4 (fun _ => 1) ∧
      ResidualBounds D (Fintype.card ι) M 4 4 K J L) :
    eventTV (smoothLaw ((noise (R × ι × κ)).map (pureScore M A s)) η)
      (smoothLaw ((noise (comparisonIndex ι R M)).map (comparisonGaussian M A s)) η) ≤
      ((2 + Real.sqrt 2) * rate K J 4 (cycleError M (Fintype.card ι) L)) *
        (Fintype.card I : ℝ) ^ 2 / η ^ 2 := by
  let r := rate K J 4 (cycleError M (Fintype.card ι) L)
  have hr : 0 ≤ r := rate_nonneg (ι := ι) M 4 hK hJ
  have h₂ : rate K J 2 (cycleError M (Fintype.card ι) L) ≤ r := by
    have hx : 0 ≤ cycleError M (Fintype.card ι) L := by unfold cycleError; positivity
    have hc : 0 ≤ countConstant (4*K*J) := by unfold countConstant; positivity
    unfold r rate
    gcongr
    norm_num
  have hw : ∀ _ : ℕ, |(1 : ℝ)| ≤ 1 := fun _ => by simp
  have he : 2*r + Real.sqrt (2*r^2) = (2 + Real.sqrt 2)*r := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hr, add_mul]
  rw [← he]
  refine pureScore_smooth_tv_of_sums M A s (by positivity) ?_ ?_ hη
  · intro i j hij
    obtain ⟨D, heq, hd⟩ := hm i j hij
    rw [heq]
    have h := grouped_bound hd Fintype.card_pos hL ha hK hJ (by decide) (by decide)
      (h₂.trans hs) zero_le_one hw
    norm_num at h
    exact h.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  · intro i j hij
    obtain ⟨D, heq, hd⟩ := hv i j hij
    rw [heq]
    have h := grouped_bound hd Fintype.card_pos hL ha hK hJ (by decide) (by decide)
      hs zero_le_one hw
    norm_num at h
    exact (le_abs_self _).trans h

end
end GraphClustering.Cycle
