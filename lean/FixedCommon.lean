module

public import FixedTest
public import FixedDiagonal
public import FixedObserve
public import LocalLoadingMoments

/-! The testing result for two degree parameters and two boundary triples.
The measurable decision sees only the graph and feature matrix. -/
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

/-- One test for the common-degree branch, without any supplied path or variance estimates. -/
theorem common_degree_test (hδ : 0 < δ) (hη : InBox δ R η)
    (hτ : τ < 1) (hB : B < 1) (he : Admissible η τ B e) (hf : Admissible η τ B f)
    (hb : Moments η e b) (hb' : Moments η f b')
    (hν : 0 ≤ ν) (hν' : 0 ≤ ν') (h₁ : ν * rawNorm η e = 1) (h₂ : ν' * rawNorm η f = 1)
    (hcov : Degree.covariance η e ≠ Degree.covariance η f) (hp : Aspect p D) :
    ∃ E : ∀ n, Set (Degree.Graph n × Entries n (p n)), (∀ n, MeasurableSet (E n)) ∧
      Tendsto (fun n => ((network n (p n) η e.2.2 ν b).map eraseAux).real (E n)ᶜ) atTop (𝓝 0) ∧
      Tendsto (fun n => ((network n (p n) η f.2.2 ν' b').map eraseAux).real (E n)) atTop (𝓝 0) := by
  have hr := profile_overlap_strict hδ hη hτ hB hf he hcov.symm
  apply diagonal_observable_test
  intro ξ hξ
  obtain ⟨m, ε, hs, htime⟩ := choose_cutoff hr.1.le hr.2 hξ
  obtain ⟨s,ha,hb₂,hz,hz'⟩ := select_atoms hδ hη hτ hB he hf h₁ h₂ hs.pos
  let w := weight η e
  let U := fun n => fixedRule n (p n) ℓ m s w
  have hm (n : ℕ) := (U n).measurable_accept m
  have hf₁ := fixed_error hδ hη (he.abs_le.trans hτ.le) hb hν hp hs hξ htime s w
    (by simp : |(1:ℝ)| ≤ 1) ha hz (fun n => ((U n).accept m)ᶜ) (fun n => (hm n).compl)
    (by
      intro n o herr x hx
      have hlow : (U n).score o ≤ testTime m / 2 :=
        le_of_not_gt fun hgt => herr ⟨Set.mem_univ _, hgt⟩
      change testTime m / 3 ≤ |(U n).score o - scoreMean m x|
      exact le_trans (by linarith only [hs.first x hx, hlow]) (neg_le_abs _))
  have hf₂ := fixed_error hδ hη (hf.abs_le.trans hτ.le) hb' hν' hp hs hξ htime s w
    ((abs_of_pos hr.1).le.trans hr.2.le) hb₂ hz' (fun n => (U n).accept m) hm
    (by
      intro n o herr x hx
      have hhigh : testTime m / 2 < (U n).score o := herr.2
      change testTime m / 3 ≤ |(U n).score o - scoreMean m x|
      exact le_trans (by linarith only [hs.second x hx, hhigh]) (le_abs_self _))
  filter_upwards [hf₁, hf₂] with n hn hn'
  exact ⟨(U n).accept m, hm n, fixedRule_aux m s w, hn, hn'⟩


end GraphClustering.LocalLaw
end
