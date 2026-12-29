module

public import PairGrowingRule
public import PairGrowingObserved

/-! Proposition 3 using the growing cutoff and a fixed posterior sampling table. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LocalLaw

variable {ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {q : ℕ → ℕ} {a : ℕ}

/-- Remove the common posterior sampling randomness. The sum of the
two error probabilities cannot increase at sufficiently large dimensions. -/
theorem growing_observable (P Q : Population ℓ) (heq : P.η = Q.η)
    (E : ∀ n, Set (Observation n (q n) ℓ)) (hm : ∀ n, MeasurableSet (E n))
    (hp : Tendsto (fun n => (PairTest.network n (q n) P.η P.τ P.ν P.b).real (E n)ᶜ)
      atTop (𝓝 0))
    (hq : Tendsto (fun n => (PairTest.network n (q n) Q.η Q.τ Q.ν Q.b).real (E n))
      atTop (𝓝 0)) :
    ∃ F : ∀ n, Set (Graph n × Entries n (q n)), (∀ n, MeasurableSet (F n)) ∧
      Tendsto (fun n => (P.observed n (q n)).real (F n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => (Q.observed n (q n)).real (F n)) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (select_observed P Q heq)
  let risk := fun n => (PairTest.network n (q n) P.η P.τ P.ν P.b).real (E n)ᶜ +
    (PairTest.network n (q n) Q.η Q.τ Q.ν Q.b).real (E n)
  have h (n : ℕ) : ∃ F : Set (Graph n × Entries n (q n)), MeasurableSet F ∧
      (N ≤ n → (P.observed n (q n)).real Fᶜ + (Q.observed n (q n)).real F ≤ risk n) := by
    by_cases hle : N ≤ n
    · obtain ⟨F,hF,hb⟩ := hN n hle (q n) (E n) (hm n)
      exact ⟨F,hF,fun _ => hb⟩
    exact ⟨∅,MeasurableSet.empty,fun hn => (hle hn).elim⟩
  choose F hF hbound using h
  have hlim := hp.add hq
  rw [add_zero] at hlim
  refine ⟨F,hF,?_,?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (le_add_of_nonneg_right measureReal_nonneg).trans (hbound n hn)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (le_add_of_nonneg_left measureReal_nonneg).trans (hbound n hn)

/-- Both branches of the manuscript's test. The event is measurable
in the graph and the feature matrix alone. -/
theorem proposition3_growing (P Q : Population ℓ) (hP : P.AtBoundary) (hQ : Q.AtBoundary)
    (hne : P.covariance ≠ Q.covariance) (ha : Aspect q a) :
    ∃ F : ∀ n, Set (Graph n × Entries n (q n)), (∀ n, MeasurableSet (F n)) ∧
      Tendsto (fun n => (P.observed n (q n)).real (F n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => (Q.observed n (q n)).real (F n)) atTop (𝓝 0) := by
  by_cases heq : P.η = Q.η
  · obtain ⟨B₂,h₁,h₂⟩ := exists_between (max_lt hP.1 hQ.1)
    have h := growing_rule hP hQ heq hne ha h₁ h₂
    let V := fun n => pathRule n (q n) P.η P.triple (walkCutoff n B₂)
    exact growing_observable P Q heq (fun n => (V n).accept n)
      (fun n => (V n).measurable_accept n) h.1 h.2
  · obtain ⟨δ,R,hδ,hp,hq⟩ := P.common_box Q
    obtain ⟨E,hm,hi,hμ,hν⟩ := different_parameters hδ hp hq heq
      P.interaction.le Q.interaction.le q P.ν Q.ν P.b Q.b
    simp_rw [Population.observed,observedLaw_eq hδ hp,observedLaw_eq hδ hq]
    exact erase_auxiliaries _ _ E hm hi hμ hν

end GraphClustering.LocalLaw
end
