module

public import CycleMultiGroup

/-! Conditional forms of (57) and (64) for the actual Gaussian scores,
with local estimates on diagram classes and finite regrouping identities. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I R ι κ ρ : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
  {A : I → Coordinate ι κ} {s : I → R} {b : I → ℝ} {D : ResidualTerms ρ}
  {M j : ℕ} {K J L v H : ℝ}

theorem even_power (j M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (mix : Bool) :
    (∫ z, |jointScore M A s b mix z|^(2*j) ∂Measure.pi (fun _ : R => noise (ι × κ))) =
      wickSum (2*j) M A s b mix := by
  simp only [(show Even (2*j) from ⟨j, two_mul j⟩).pow_abs]
  exact integral_score_power (2*j) M A s b (fun _ => mix)

/-- Equation (57) with the option of a signed combination of differences.
The number of remaining traces is exactly the moment order. -/
theorem mixed_moment (hg : RegroupMixed j M A s b D)
    (hd : ResidualBounds D (Fintype.card ι) M (2*j) (2*j) K J L)
    (hj : 0 < j) (hL : 1 ≤ L) (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : rate K J (2*j) (cycleError M (Fintype.card ι) L) ≤ 1/2) :
    (∫ z, |∑ i, b i * ((A i).centered M (z (s i)) -
        weightedScore M (A i).c (A i).H (noiseMatrix (z (s i))))|^(2*j)
        ∂Measure.pi (fun _ : R => noise (ι × κ))) ≤
      2 * (rate K J (2*j) (cycleError M (Fintype.card ι) L))^j := by
  have h := grouped_bound hd Fintype.card_pos hL ha hK hJ (by omega) (by omega) hs
    zero_le_one (w := fun _ => 1) (by simp)
  rw [one_mul, show (2*j+1)/2 = j by omega] at h
  have he := (even_power j M A s b true).trans hg
  simpa only [jointScore, centeredScore, ite_true] using
    he.le.trans ((le_abs_self _).trans h)

/-- Equation (64). The sum over the signs of the labels in each complete
pair is taken before the absolute value of the residual contributions. -/
theorem score_moment (hg : Regroup j M A s b D)
    (hd : ResidualBounds D (Fintype.card ι) M (2*j) 1 K J L)
    (hj : 0 < j) (hL : 1 ≤ L) (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : rate K J (2*j) (cycleError M (Fintype.card ι) L) ≤ 1/2)
    (hv : max 1 (comparisonVar M A s b) ≤ v) :
    (∫ z, |∑ i, b i * (A i).centered M (z (s i))|^(2*j)
        ∂Measure.pi (fun _ : R => noise (ι × κ))) ≤
      (1 + 54 * countConstant (4*K*J) * (2 * (j : ℝ))^5 *
        cycleError M (Fintype.card ι) L) * v^j * Nat.doubleFactorial (2*j-1) := by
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
  have h := grouped_bound hd Fintype.card_pos hL ha hK hJ (by omega) le_rfl hs hp hw
  have he := (even_power j M A s b false).trans hg
  simp only [jointScore, centeredScore, Bool.false_eq_true, ite_false, sub_zero] at he
  apply he.le.trans
  apply (add_le_add (paired_bound hq hv (le_refl j)) ((le_abs_self _).trans h)).trans_eq
  simp only [rate, paired, Nat.cast_mul, Nat.cast_ofNat, show (1+1)/2 = (1:ℕ) by decide,
    pow_one]
  ring

/-- All required even orders. The witness for each order contains only
finite sums and pointwise bounds, with no assumed moment inequalities. -/
def Groups (ρ : Type*) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (M : ℕ) (H K J L : ℝ) : Prop :=
  ∀ j : ℕ, 0 < j → 2 * (j : ℝ) ≤ H →
    ∃ D : ResidualTerms ρ, Regroup j M A s b D ∧
      ResidualBounds D (Fintype.card ι) M (2*j) 1 K J L

theorem score_moments (hg : Groups ρ A s b M H K J L)
    (hL : 1 ≤ L) (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hs : 27 * (countConstant (4*K*J) * H^5 * cycleError M (Fintype.card ι) L) ≤ 1/2)
    (hv : max 1 (comparisonVar M A s b) ≤ v) :
    ScoreMomentEstimate (Measure.pi (fun _ : R => noise (ι × κ)))
      (fun z => ∑ i, b i * (A i).centered M (z (s i))) H v
      (54 * countConstant (4*K*J)) (cycleError M (Fintype.card ι) L) := by
  intro j hj hjH
  obtain ⟨D, hid, hd⟩ := hg j hj hjH
  have hr : rate K J (2*j) (cycleError M (Fintype.card ι) L) ≤ 1/2 := by
    have hc : 0 ≤ countConstant (4*K*J) := by unfold countConstant; positivity
    have ha' : 0 ≤ cycleError M (Fintype.card ι) L := by unfold cycleError; positivity
    apply le_trans _ hs
    unfold rate
    push_cast
    gcongr
  refine ⟨?_, score_moment hid hd hj hL ha hK hJ hr hv⟩
  simp only [(show Even (2*j) from ⟨j, two_mul j⟩).pow_abs]
  simpa only [jointScore, centeredScore, Bool.false_eq_true, ite_false, sub_zero] using
    integrable_power (2*j) M A s b false

end
end GraphClustering.Cycle.Multi
