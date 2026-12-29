module

public import PairTest
public import ProfileDistinct
public import CycleMeanPair

/-! The test in Appendix E with the Hermite-corrected cycle score.
The first moment and square integrability follow from the independent
Gaussian entries. The uniform bound on the variance is a separate input. -/

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

namespace GraphClustering.PairTest

open GraphClustering.Cycle

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- The sum of corrected traces in (9) for one network at the last order. -/
def cycleScore (n : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 3 (testM n), cycle k H Y / (2 * (k : ℝ))

theorem cycleScore_memLp (n : ℕ) (H : Matrix ι ι ℝ) (Y : Matrix ι κ ℝ) :
    MemLp (fun z => cycleScore n H (noiseMatrix z + Y)) 2 (noise (ι × κ)) := by
  unfold cycleScore
  refine memLp_finsetSum _ fun k _ => ?_
  apply (memLp_two_iff_integrable_sq ((integrable_cycle k H Y).div_const _).1).mpr
  simp only [div_pow, sq (cycle _ _ _)]
  exact (integrable_cycle_mul k k H H Y Y).div_const _

theorem cycleScore_mean [Nonempty ι] [Nonempty κ] (n : ℕ) (H : Matrix ι ι ℝ)
    {ν : ℝ} (hν : 0 ≤ ν) (X : ι → ℝ) (U : κ → ℝ) :
    (∫ z, cycleScore n H (noiseMatrix z + shift (cycleScale ι κ) ν X U)
      ∂noise (ι × κ)) = scoreMean n (signal H ν X U) := by
  unfold cycleScore scoreMean
  rw [integral_finsetSum _ (fun k _ => (integrable_cycle k H _).div_const _)]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) (Finset.mem_Icc.mp hk).1
  rw [integral_div, cycle_mean H hν X U hk']

abbrev Entries (n p : ℕ) := Fin n × Fin p → ℝ

/-- At each retained draw of the information, the observed statistic
must be the same rule applied to the translated Gaussian matrix.
H, X, U and ν are fixed before z is drawn. -/
def Law.CycleConditions {O I : Type*} [MeasurableSpace O] [MeasurableSpace I]
    {n p : ℕ} (P : Law O I (Entries n p)) (V : Rule O) (r K C : ℝ) : Prop :=
  0 < n ∧ 0 < p ∧ P.noise = GraphClustering.Cycle.noise (Fin n × Fin p) ∧
  ∀ i ∈ P.good, (∀ z, P.observe (i,z) ∈ V.normalized) ∧
    ∃ (H : Matrix (Fin n) (Fin n) ℝ) (ν : ℝ) (X : Fin n → ℝ) (U : Fin p → ℝ),
      0 ≤ ν ∧ |signal H ν X U - r| ≤ K * (n : ℝ) ^ (-(1 : ℝ) / 3) ∧
      (∀ z, P.score V i z =
        cycleScore n H (noiseMatrix z + shift (cycleScale (Fin n) (Fin p)) ν X U)) ∧
      variance (P.score V i) P.noise ≤ C * (testTime n + 1)

theorem Law.CycleConditions.moments {O I : Type*} [MeasurableSpace O] [MeasurableSpace I]
    {n p : ℕ} {P : Law O I (Entries n p)} {V : Rule O} {r K C : ℝ}
    (h : P.CycleConditions V r K C) : P.Moments V n r K C := by
  obtain ⟨hn, hp, hnoise, hi⟩ := h
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  intro i hg
  obtain ⟨hok, H, ν, X, U, hν, hs, hscore, hv⟩ := hi i hg
  refine ⟨hok, signal H ν X U, hs, ?_, ?_, hv⟩
  · rw [funext hscore, hnoise]
    exact cycleScore_memLp n H _
  · rw [funext hscore, hnoise]
    exact cycleScore_mean n H hν X U

open GraphClustering.Degree

/-- The common-degree case of Proposition 3 conditional on the good-event
and variance estimates. The second law has profile overlap with the first
law as its limiting signal. -/
theorem consistent_cycles {ℓ : ℕ} [NeZero ℓ] {δ R τ B K C : ℝ}
    {η : Param ℓ} {e e' : Triple ℓ}
    (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hdiff : Degree.covariance η e ≠ Degree.covariance η e')
    {O I : ℕ → Type*} [∀ n, MeasurableSpace (O n)] [∀ n, MeasurableSpace (I n)]
    {p : ℕ → ℕ} (V : ∀ n, Rule (O n)) (P Q : ∀ n, Law (O n) (I n) (Entries n (p n)))
    (hK : 0 < K) (hC : 0 ≤ C)
    (hp : Tendsto (fun n => (P n).failure) atTop (𝓝 0))
    (hq : Tendsto (fun n => (Q n).failure) atTop (𝓝 0))
    (h₁ : ∀ᶠ n in atTop, (P n).CycleConditions (V n) 1 K C)
    (h₂ : ∀ᶠ n in atTop, (Q n).CycleConditions (V n)
      (∑' i, profile η e' i * profile η e i) K C) :
    Tendsto (fun n => (P n).observed.real ((V n).accept n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => (Q n).observed.real ((V n).accept n)) atTop (𝓝 0) := by
  have hr := profile_overlap_strict hδ hη hτ hB he' he hdiff.symm
  exact consistent V P Q hr.1.le hr.2 hK hC hp hq
    (h₁.mono fun _ h => h.moments) (h₂.mono fun _ h => h.moments)

end GraphClustering.PairTest
end
