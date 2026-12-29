module

public import PairTestCycle
public import CycleMeanVariance

/-! Specialization of the exact second moment to the test in Appendix E. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open GraphClustering.Cycle GraphClustering.Degree

namespace GraphClustering.PairTest

theorem cycleScore_eq_weightedScore {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (n : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    cycleScore n H Y = weightedScore (testM n) (fun _ => 1) H Y := by
  unfold cycleScore weightedScore
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv, one_div, mul_comm]

/-- With tr(H²) = n the comparison variance is exactly the time in the test.
The remaining terms are an explicit finite sum of Gaussian pairings. -/
theorem variance_cycleScore {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) (htr : Matrix.trace (H * H) = n)
    {ν : ℝ} (hν : 0 ≤ ν) (X : Fin n → ℝ) (U : Fin p → ℝ) :
    variance (fun z => cycleScore n H
      (noiseMatrix z + shift (cycleScale (Fin n) (Fin p)) ν X U))
      (noise (Fin n × Fin p)) =
    testTime n + scoreRemainder (testM n) (fun _ => 1) H
      (shift (cycleScale (Fin n) (Fin p)) ν X U) (signal H ν X U) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  have hnn : (n : ℝ) ≠ 0 := by positivity
  simp only [cycleScore_eq_weightedScore, variance_weightedScore _ _ hH hν X U,
    comparisonCov, htr, Fintype.card_fin, div_self hnn, one_pow, mul_one,
    testTime, cycleTime, Nat.cast_one, one_mul, testM]

/-- A deterministic upper bound on the remainder suffices on the good information. -/
def Law.PairingConditions {O I : Type*} [MeasurableSpace O] [MeasurableSpace I]
    {n p : ℕ} (P : Law O I (Entries n p)) (V : Rule O) (r K C : ℝ) : Prop :=
  0 < n ∧ 0 < p ∧ P.noise = GraphClustering.Cycle.noise (Fin n × Fin p) ∧
  ∀ i ∈ P.good, (∀ z, P.observe (i,z) ∈ V.normalized) ∧
    ∃ (H : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ) (X : Fin n → ℝ) (U : Fin p → ℝ),
      H.IsSymm ∧ Matrix.trace (H * H) = n ∧ 0 ≤ ν ∧ |signal H ν X U - r| ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
      (∀ z, P.score V i z =
        cycleScore n H (noiseMatrix z + shift (cycleScale (Fin n) (Fin p)) ν X U)) ∧
      scoreRemainder (testM n) (fun _ => 1) H
        (shift (cycleScale (Fin n) (Fin p)) ν X U) (signal H ν X U) ≤ C * (testTime n + 1)

theorem Law.PairingConditions.cycles {O I : Type*} [MeasurableSpace O] [MeasurableSpace I]
    {n p : ℕ} {P : Law O I (Entries n p)} {V : Rule O} {r K C : ℝ}
    (h : P.PairingConditions V r K C) : P.CycleConditions V r K (1 + C) := by
  obtain ⟨hn, hp, hnoise, hi⟩ := h
  refine ⟨hn, hp, hnoise, fun i hg => ?_⟩
  obtain ⟨hok, H, ν, X, U, hH, htr, hν, hs, hscore, hrem⟩ := hi i hg
  refine ⟨hok, H, ν, X, U, hν, hs, hscore, ?_⟩
  rw [funext hscore, hnoise, variance_cycleScore hn hp hH htr hν X U]
  linarith only [hrem]

/-- The common-degree case of Proposition 3 conditional on the good-event
and finite pairing bounds. The second law has profile overlap with the first
law as its limiting signal. -/
theorem consistent_of_pairings {ℓ : ℕ} [NeZero ℓ] {δ R τ B K C : ℝ}
    {η : Param ℓ} {e e' : Triple ℓ}
    (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hdiff : Degree.covariance η e ≠ Degree.covariance η e')
    {O I : ℕ → Type*} [∀ n, MeasurableSpace (O n)] [∀ n, MeasurableSpace (I n)]
    {p : ℕ → ℕ} (V : ∀ n, Rule (O n)) (P Q : ∀ n, Law (O n) (I n) (Entries n (p n)))
    (hK : 0 < K) (hC : 0 ≤ C)
    (hp : Tendsto (fun n => (P n).failure) atTop (𝓝 0))
    (hq : Tendsto (fun n => (Q n).failure) atTop (𝓝 0))
    (h₁ : ∀ᶠ n in atTop, (P n).PairingConditions (V n) 1 K C)
    (h₂ : ∀ᶠ n in atTop, (Q n).PairingConditions (V n)
      (∑' i, profile η e' i * profile η e i) K C) :
    Tendsto (fun n => (P n).observed.real ((V n).accept n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => (Q n).observed.real ((V n).accept n)) atTop (𝓝 0) := by
  exact consistent_cycles hδ hη hτ hB he he' hdiff V P Q hK (add_nonneg zero_le_one hC)
    hp hq (h₁.mono fun _ h => h.cycles) (h₂.mono fun _ h => h.cycles)

end GraphClustering.PairTest
end
