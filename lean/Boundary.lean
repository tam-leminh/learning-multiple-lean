module

public import Necessity
public import Horizon

/-!
Appendix J at λ = 1. The bound in (18) contains a sum over the shells,
the innermost ball and a remainder. Each of the three tends to zero.
-/

@[expose] public section
open MeasureTheory Filter
open scoped Topology
namespace GraphClustering
noncomputable section

def boundaryTime (n : ℕ) : ℝ := Real.log n / 6

/-- The right side of (18) at λ = 1 for a common constant C.
The last barrier has the stated form once J ≥ 1. -/
def momentBound (m d : ℕ) (L C ε : ℝ) (n : ℕ) : ℝ :=
  let T := boundaryTime n
  let J := boundaryHorizon T
  C * (shellSum m d L ε J + innermostTerm m d L T (shellScale J) (cycleTime m J) +
    (1 / (n : ℝ)) ^ 2)

theorem momentBound_tendsto_zero {m d : ℕ} (hmd : m < 2 * d)
    {L : ℝ} (hL : 0 ≤ L) (C : ℝ) {ε : ℕ → ℝ}
    (he : ∀ n, 0 < ε n) (hlim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => momentBound m d L C (ε n) n) atTop (𝓝 0) := by
  have hT : Tendsto boundaryTime atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0 : ℝ) < 6)
  let J (n : ℕ) := boundaryHorizon (boundaryTime n)
  have hs : Tendsto (fun n => shellScale (J n) / boundaryTime n) atTop (𝓝 1) :=
    boundaryHorizon_scale_tendsto hT
  have ht : Tendsto (fun n => cycleTime m (J n) / boundaryTime n) atTop (𝓝 (m : ℝ)) :=
    cycleTime_horizon_tendsto m hT
  have outer := shellSum_tendsto_zero hmd hL (fun n => (he n).le) hlim J
  have inner := innermostTerm_tendsto_zero hmd L hT hs ht
  have tail : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h := ((outer.add inner).add (tail.pow 2)).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0), zero_add, zero_add, mul_zero] at h
  exact h

/-- Conditional reduction for Theorem 2(ii). The hypothesis h supplies the
model-specific restrictions and the bound in (18).
The same prior π and full densities P must work for all tolerances. -/
theorem necessity_of_equation18 {Θ : Type*} [MeasurableSpace Θ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {π : Measure Θ} [IsProbabilityMeasure π]
    {Q : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
    {c : Θ → ℝ} (hc : Measurable c) {B : ℝ} (hb : ∀ θ, |c θ| ≤ B)
    {m d : ℕ} (hmd : m < 2 * d)
    {P : ∀ n, Θ × Ω n → ℝ} (hp : ∀ n, Integrable (P n) (π.prod (Q n)))
    (hn : ∀ n z, 0 ≤ P n z)
    (h : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Antitone ε → Tendsto ε atTop (𝓝 0) →
      ∀ ξ : ℝ, 0 < ξ → ξ < 1 → ∃ (L C : ℝ) (D : ℕ → ℝ), 0 ≤ L ∧ 0 < C ∧
        Tendsto D atTop (𝓝 (2 * ξ)) ∧
        ∀ᶠ n in atTop, hasRestriction π (Q n) c B (ε n) (P n) (D n)
          (momentBound m d L C (ε n) n)) :
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Antitone ε → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => bestSuccess π (Q n) c (ε n) (P n)) atTop (𝓝 0) := by
  intro ε he hmono hlim
  apply necessity_of_restricted_moments hc hb he hp hn
  intro ξ hξ hξ'
  obtain ⟨L, C, D, hL, _, hD, hr⟩ := h ε he hmono hlim ξ hξ hξ'
  exact ⟨D, _, hD, momentBound_tendsto_zero hmd hL C he hlim, hr⟩

end
end GraphClustering
