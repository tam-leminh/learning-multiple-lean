module

public import UniformLists
public import UniformCandidateSpec

/-! Candidate profiles in Appendix O. The search horizon uses the sample size alone. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Inference GraphClustering.CandidateNet
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Uniform


/-- Lemma 21. Fix one construction for the class and the enlarged
subcritical interval. The degree-vector program is generated from the
dimension, sample size and a fixed grid scale. Its output lists each net
at levels 1 through the search horizon without duplicates, together with
the fitted covariances. A single event controls the lists across all scales
and choices of side information. -/
theorem lemma21 {ℓ : ℕ} [NeZero ℓ] (F : Classes ℓ) {B : ℝ}
    (hB : F.limit < B) (hB' : B < 1) :
    ∃ (S : Setup F B) (K C : ℝ), 1 ≤ K ∧ 1 ≤ C ∧
      (∀ (n : ℕ) (x : Graph n) (g : Given) (p : Info) (j : ℕ), j ≤ searchHorizon n →
        ((S.net n (CandidateNet.fit F x) g p j).card:ℝ) ≤ K * (1/spacing j)^(dimension ℓ g)) ∧
      (∃ A D : ℕ, ∀ᶠ n : ℕ in atTop,
        let c := UniformLists.generate ℓ n (NetFit.scale_pos F.δ F.R)
        ∀ (G : Graph n) (g : Given) (a : Info),
          let d := degreeInput G
          let xs := c.run S g a d
          c.Safe S g a d ∧ c.work S g a d ≤ A * (n+1)^D ∧
          c.pre.output F d = CandidateNet.fit F G ∧ xs = GraphSweep.rows S g a G ∧
          xs.length = searchHorizon n ∧
          ∀ j < searchHorizon n, ∃ ys, xs[j]? = some ys ∧ (ys.map Prod.fst).Nodup ∧
            ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ ys ↔
              e ∈ S.net n (CandidateNet.fit F G) g a (j+1) ∧
              v = Degree.covariance (CandidateNet.fit F G) e) ∧
      ∀ (levels : ℕ → ℝ) (A : ℝ), 0 < A → Window levels A →
      ∀ᶠ n in atTop,
        (∀ (x : Graph n) (g : Given) (p : Info), Packed S n (CandidateNet.fit F x) g p) ∧
        ∀ P ∈ F.atLevel (levels n), ∃ E : Set (Graph n), MeasurableSet E ∧
          graphAvg P.η P.τ (Set.indicator E (fun _ => 1)) ≤ C/(n:ℝ) ∧
          ∀ x ∉ E, ∀ g, Quality S n P (CandidateNet.fit F x) g C (levels n) := by
  obtain ⟨S⟩ := setup F hB hB'
  obtain ⟨K,hK,hall⟩ := S.total_all
  obtain ⟨C,hC,hstat⟩ := S.list_law
  refine ⟨S,K,C,hK,hC,hall,?_,?_⟩
  · obtain ⟨A,D,h⟩ := UniformLists.polynomial S
    refine ⟨A,D,?_⟩
    filter_upwards [h] with n hn
    intro c G g a d xs
    obtain ⟨hs,hw,he,hr⟩ := hn G g a
    have hx : xs = GraphSweep.rows S g a G := hr
    refine ⟨hs,hw,he,hx,?_⟩
    rw [hx]
    exact ⟨UniformCandidate.rows_length S g a G,UniformCandidate.rows_spec S g a G⟩
  intro levels A hA hw
  filter_upwards [hstat levels A hA hw] with n hn
  refine ⟨hn.1,?_⟩
  intro P hp
  exact ⟨S.failure n P C (levels n),S.failure_measurable P n C _,hn.2 P hp,
    fun _ hx => not_not.mp hx⟩

end GraphClustering.Uniform
end
