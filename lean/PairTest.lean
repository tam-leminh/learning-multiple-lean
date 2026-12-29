module

public import PairTestBound

/-! Proposition 3, Case 2. Consistency of the common score test given
the signal approximation and the conditional first two moments. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace GraphClustering.PairTest

/-- On the good information, normalization succeeds and the signal s lies
in the indicated neighborhood of its limit r. The moments integrate over
only the second factor of the sampling law. -/
def Law.Moments {O I Z : Type*} [MeasurableSpace O] [MeasurableSpace I] [MeasurableSpace Z]
    (P : Law O I Z) (U : Rule O) (n : ℕ) (r K C : ℝ) : Prop :=
  ∀ i ∈ P.good, (∀ z, P.observe (i,z) ∈ U.normalized) ∧
    ∃ s : ℝ, |s - r| ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
      MemLp (P.score U i) 2 P.noise ∧
      (∫ z, P.score U i z ∂P.noise) = scoreMean n s ∧
      variance (P.score U i) P.noise ≤ C * (testTime n + 1)

variable {O I Z : ℕ → Type*} [∀ n, MeasurableSpace (O n)]
  [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSpace (Z n)]

/-- The same measurable decision event has vanishing error under the two laws.
The data and information spaces may vary with n. -/
theorem consistent (U : ∀ n, Rule (O n)) (P Q : ∀ n, Law (O n) (I n) (Z n))
    {r K C : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) (hK : 0 < K) (hC : 0 ≤ C)
    (hp : Tendsto (fun n => (P n).failure) atTop (𝓝 0))
    (hq : Tendsto (fun n => (Q n).failure) atTop (𝓝 0))
    (hm₁ : ∀ᶠ n in atTop, (P n).Moments (U n) n 1 K C)
    (hm₂ : ∀ᶠ n in atTop, (Q n).Moments (U n) n r K C) :
    Tendsto (fun n => (P n).observed.real ((U n).accept n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => (Q n).observed.real ((U n).accept n)) atTop (𝓝 0) := by
  have htime := testTime_tendsto.eventually (eventually_ge_atTop 1)
  have hsep := score_separation hr hr1 hK
  constructor
  · apply error_tendsto_zero (C := C) (fun _ => measureReal_nonneg) hp
    filter_upwards [htime, hsep, hm₁] with n hn hs hm
    apply (P n).error_bound (U n) hn hC ((U n).measurable_accept n).compl
    intro i hi
    obtain ⟨hok, s, hsignal, hlp, hmean, hvar⟩ := hm i hi
    refine ⟨hlp, hvar, fun z hz => ?_⟩
    have hlow : (P n).score (U n) i z ≤ testTime n / 2 :=
      le_of_not_gt fun hgt => hz ⟨hok z, hgt⟩
    rw [hmean]
    exact le_trans (by linarith only [(hs s).1 hsignal, hlow]) (neg_le_abs _)
  · apply error_tendsto_zero (C := C) (fun _ => measureReal_nonneg) hq
    filter_upwards [htime, hsep, hm₂] with n hn hs hm
    apply (Q n).error_bound (U n) hn hC ((U n).measurable_accept n)
    intro i hi
    obtain ⟨_, s, hsignal, hlp, hmean, hvar⟩ := hm i hi
    refine ⟨hlp, hvar, fun z hz => ?_⟩
    have hhigh : testTime n / 2 < (Q n).score (U n) i z := hz.2
    rw [hmean]
    exact le_trans (by linarith only [(hs s).2 hsignal, hhigh]) (le_abs_self _)

end GraphClustering.PairTest
end
