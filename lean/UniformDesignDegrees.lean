module

public import UniformDesignLists
public import UniformLemma21

/-! The separate list guarantee needs only the observed degree vector,
the available side information and a finite collection of constants. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle
open GraphClustering.Inference GraphClustering.CandidateNet
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.UniformDesign

namespace Degrees
variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ}
    (w : Constants) (t : Lists.Tuning) (c : UniformLists.Program ℓ n)
    (g : Given) (a : Info) (d : Fin n → ℝ)

def estimate : Param ℓ :=
  let z := NetFit.fitInput w.lo w.hi (c.pre.hist d)
  (fun i => (c.pre.weight i).eval z,fun i => (c.pre.rate i).eval z)

def domain : Prop :=
  let z := NetFit.fitInput w.lo w.hi (c.pre.hist d)
  (∀ i, (c.pre.freq i).safe d) ∧ ∀ i, (c.pre.weight i).safe z ∧ (c.pre.rate i).safe z

def evaluate : Result (Param ℓ × List (List (Work.Packet ℓ))) :=
  let η := estimate w c d
  let out := Lists.evaluate w (c.search g) t a η
  ⟨(η,out.value),domain w c d ∧ out.safe,c.pre.ops + out.work⟩

theorem evaluate_eq [NeZero ℓ] (S : Setup F B) :
    evaluate (constants F) (Lists.tuning S) c g a d =
      ⟨(c.pre.output F d,c.run S g a d),c.Safe S g a d,c.work S g a d⟩ := by
  simp only [evaluate,Lists.evaluate_eq]
  rfl

end Degrees

/-- Lemma 21, now Lemma 22 in the paper. The output contains the degree fit and
the lists with fitted covariances at all levels of the search. -/
theorem lemma21 {ℓ : ℕ} [NeZero ℓ] (F : Classes ℓ) {B : ℝ}
    (hB : F.limit < B) (hB' : B < 1) :
    ∃ (S : Setup F B) (u : Constants) (t : Lists.Tuning) (K C : ℝ), 1 ≤ K ∧ 1 ≤ C ∧
      (∀ (n : ℕ) (x : Graph n) (g : Given) (p : Info) (j : ℕ), j ≤ searchHorizon n →
        ((S.net n (CandidateNet.fit F x) g p j).card:ℝ) ≤ K * (1/spacing j)^(dimension ℓ g)) ∧
      (∃ A D : ℕ, ∀ᶠ n : ℕ in atTop,
        let c := UniformLists.generate ℓ n u.positive
        ∀ (G : Graph n) (g : Given) (a : Info),
          let d := degreeInput G
          let r := Degrees.evaluate u t c g a d
          let xs := r.value.2
          r.safe ∧ r.work ≤ A * (n+1)^D ∧
          r.value.1 = CandidateNet.fit F G ∧ xs = GraphSweep.rows S g a G ∧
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
  obtain ⟨S,K,C,hK,hC,hall,⟨A,D,h⟩,hs⟩ := Uniform.lemma21 F hB hB'
  refine ⟨S,constants F,Lists.tuning S,K,C,hK,hC,hall,⟨A,D,?_⟩,hs⟩
  filter_upwards [h] with n hn
  intro c G g a d
  simp only [Degrees.evaluate_eq]
  exact hn G g a

end GraphClustering.UniformDesign
end
