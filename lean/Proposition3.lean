module

public import Population
public import FixedModel
public import FixedUniform

/-! Proposition 3. Here p is any sequence of feature dimensions comparable to n.
The same event is used under both laws and only depends on the two observed arrays. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter
open GraphClustering.Degree
open scoped Topology Classical

namespace GraphClustering.LocalLaw

open GraphClustering.PairTest

variable {ℓ : ℕ} [NeZero ℓ] {δ R τ B ν ν' : ℝ} {η η' : Param ℓ} {e f : Triple ℓ}
    {b b' : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (b i)]
    [∀ i, IsProbabilityMeasure (b' i)] {p : ℕ → ℕ} {D : ℕ}

private theorem parameter_test (hδ : 0 < δ) (hη : InBox δ R η) (hη' : InBox δ R η')
    (hτ : τ < 1) (hB : B < 1) (he : Admissible η τ B e) (hf : Admissible η' τ B f)
    (hb : Moments η e b) (hb' : Moments η' f b')
    (hν : 0 ≤ ν) (hν' : 0 ≤ ν') (h₁ : ν * rawNorm η e = 1) (h₂ : ν' * rawNorm η' f = 1)
    (hcov : Degree.covariance η e ≠ Degree.covariance η' f) (hp : Aspect p D) :
    ∃ E : ∀ n, Set (Degree.Graph n × Entries n (p n)), (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n => (observedLaw n (p n) η e.2.2 ν b).real (E n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => (observedLaw n (p n) η' f.2.2 ν' b').real (E n)) atTop (𝓝 0) := by
  simp_rw [observedLaw_eq hδ hη, observedLaw_eq hδ hη']
  by_cases h : η = η'
  · subst η'
    exact common_degree_test hδ hη hτ hB he hf hb hb' hν hν' h₁ h₂ hcov hp
  obtain ⟨E,hm,hi,hμ,hμ'⟩ := different_parameters hδ hη hη' h
    (he.abs_le.trans hτ.le) (hf.abs_le.trans hτ.le) p ν ν' b b'
  exact erase_auxiliaries _ _ E hm hi hμ hμ'

/-- Distribution of the observed graph and feature entries for a single network. -/
def Population.observed (P : Population ℓ) (n q : ℕ) : Measure (Graph n × Entries n q) :=
  observedLaw n q P.η P.triple.2.2 P.ν P.b

theorem Population.observed_prob (P : Population ℓ) :
    ∀ᶠ n : ℕ in atTop, ∀ q, IsProbabilityMeasure (P.observed n q) := by
  obtain ⟨d, L, hd, hP, _⟩ := P.common_box P
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (eventually_ge_atTop (2*L^2/d))] with n hn
  unfold Population.observed
  exact fun _ => observedLaw_prob hd hP P.interaction.le hn

/-- Proposition 3 for any sequence of admissible feature dimensions.
Membership in E n selects P. Its complement selects Q. -/
theorem proposition3 (P Q : Population ℓ) (hP : P.AtBoundary) (hQ : Q.AtBoundary)
    (hne : P.covariance ≠ Q.covariance) (hp : Aspect p D) :
    ∃ E : ∀ n, Set (Graph n × Entries n (p n)), (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n => (P.observed n (p n)).real (E n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => (Q.observed n (p n)).real (E n)) atTop (𝓝 0) := by
  obtain ⟨d,L,hd,h₁,h₂⟩ := P.common_box Q
  have hτ := max_lt P.interaction Q.interaction
  have hB := max_lt hP.1 hQ.1
  have he := P.moments.admissible hd h₁ (le_max_left |P.τ| |Q.τ|)
    (P.graph_level.le.trans (le_max_left P.B Q.B))
  have hf := Q.moments.admissible hd h₂ (le_max_right |P.τ| |Q.τ|)
    (Q.graph_level.le.trans (le_max_right P.B Q.B))
  rw [← P.covariance_eq, ← Q.covariance_eq] at hne
  unfold Population.observed
  exact parameter_test (e:=P.triple) (f:=Q.triple) (η:=P.η) (η':=Q.η)
    (b:=P.b) (b':=Q.b) (ν:=P.ν) (ν':=Q.ν) hd h₁ h₂ hτ hB he hf P.moments Q.moments
    P.strength.le Q.strength.le (P.calibration hd h₁ hB he hP)
    (Q.calibration hd h₂ hB hf hQ) hne hp

/-- A single family of measurable tests works uniformly on every fixed
aspect band. Neither the band nor the target accuracy enters the test. -/
theorem proposition3_uniform (P Q : Population ℓ) (hP : P.AtBoundary) (hQ : Q.AtBoundary)
    (hne : P.covariance ≠ Q.covariance) :
    ∃ E : ∀ n q, Set (Graph n × Entries n q), (∀ n q, MeasurableSet (E n q)) ∧
      ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q, n ≤ K*q → q ≤ K*n →
        (P.observed n q).real (E n q)ᶜ ≤ ε ∧ (Q.observed n q).real (E n q) ≤ ε :=
  uniform_test P.observed Q.observed (fun _ _ hp => proposition3 P Q hP hQ hne hp)

/-- Proposition 3 in the aspect-ratio convention of Section 2. -/
theorem proposition3_band (P Q : Population ℓ) (hP : P.AtBoundary) (hQ : Q.AtBoundary)
    (hne : P.covariance ≠ Q.covariance) :
    ∃ E : ∀ n q, Set (Graph n × Entries n q), (∀ n q, MeasurableSet (E n q)) ∧
      ∀ a b : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ q : ℕ,
        (q:ℝ) / n ∈ Set.Icc a b →
        (P.observed n q).real (E n q)ᶜ ≤ ε ∧ (Q.observed n q).real (E n q) ≤ ε := by
  obtain ⟨E, hm, hu⟩ := proposition3_uniform P Q hP hQ hne
  refine ⟨E, hm, ?_⟩
  intro a b ha ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1/a) b)
  obtain ⟨hk,hk'⟩ := max_lt_iff.mp hK
  filter_upwards [hu K ε hε, eventually_gt_atTop 0] with n hn hn'
  intro q hq
  have hn₀ : 0 < (n:ℝ) := by positivity
  apply hn q
  · have he : (n:ℝ) ≤ (K:ℝ)*q := calc
      _ = 1/a * (a*n) := by field_simp
      _ ≤ _ := mul_le_mul hk.le ((le_div_iff₀ hn₀).mp hq.1) (by positivity) (by positivity)
    exact_mod_cast he
  · have he := (div_le_iff₀ hn₀).mp (hq.2.trans hk'.le)
    exact_mod_cast he

end GraphClustering.LocalLaw
end
