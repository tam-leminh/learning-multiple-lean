module

public import UniformTotal
public import UniformDesignDegrees

/-! The separate list construction also has a uniform arithmetic bound
at every dimension. The finite initial segment returns no entries. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Filter MeasureTheory
namespace GraphClustering.UniformTotal

open Degree LocalLaw Cube Replicate GraphClustering.Cycle Inference CandidateNet UniformDesign

def lists {ℓ n : ℕ} [NeZero ℓ] (N : ℕ) (u : Constants) (t : Lists.Tuning)
    (g : Given) (a : Info) (d : Fin n → ℝ) : Result (List (List (Work.Packet ℓ))) :=
  branch N n [] fun _ =>
    let c := UniformLists.generate ℓ n u.positive
    let x := Degrees.evaluate u t c g a d
    ⟨x.value.2,x.safe,x.work⟩

/-- The same fixed cutoff and charges serve all eight patterns of
available information and every degree vector from an observed graph. -/
theorem lemma21 {ℓ : ℕ} [NeZero ℓ] (F : Classes ℓ) {B : ℝ}
    (hB : F.limit < B) (hB' : B < 1) :
    ∃ (S : Setup F B) (u : Constants) (t : Lists.Tuning) (N A D : ℕ)
        (K C : ℝ), 1 ≤ K ∧ 1 ≤ C ∧
      (∀ (n : ℕ) (x : Graph n) (g : Given) (p : Info) (j : ℕ), j ≤ searchHorizon n →
        ((S.net n (CandidateNet.fit F x) g p j).card:ℝ) ≤ K * (1/spacing j)^(dimension ℓ g)) ∧
      (∀ (n : ℕ) (G : Graph n) (g : Given) (a : Info),
        let r := lists (ℓ := ℓ) N u t g a (degreeInput G)
        r.safe ∧ r.work ≤ A*(n+1)^D ∧
        r.value = (if N ≤ n then GraphSweep.rows S g a G else []) ∧
        (N ≤ n → r.value.length = searchHorizon n ∧
          ∀ j < searchHorizon n, ∃ ys, r.value[j]? = some ys ∧ (ys.map Prod.fst).Nodup ∧
            ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ ys ↔
              e ∈ S.net n (CandidateNet.fit F G) g a (j+1) ∧
              v = Degree.covariance (CandidateNet.fit F G) e)) ∧
      ∀ (levels : ℕ → ℝ) (M : ℝ), 0 < M → Window levels M →
      ∀ᶠ n in atTop, N ≤ n ∧
        (∀ (x : Graph n) (g : Given) (p : Info), Packed S n (CandidateNet.fit F x) g p) ∧
        ∀ P ∈ F.atLevel (levels n), ∃ E : Set (Graph n), MeasurableSet E ∧
          graphAvg P.η P.τ (Set.indicator E (fun _ => 1)) ≤ C/(n:ℝ) ∧
          ∀ x ∉ E, ∀ g, Quality S n P (CandidateNet.fit F x) g C (levels n) := by
  obtain ⟨S,u,t,K,C,hK,hC,hall,⟨A,D,h⟩,hs⟩ := UniformDesign.lemma21 F hB hB'
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨S,u,t,N,2*N+11+A,D+1,K,C,hK,hC,hall,?_,fun l M hm hl =>
    (eventually_ge_atTop N).and (hs l M hm hl)⟩
  intro n G g a r
  let c := UniformLists.generate ℓ n u.positive
  let x := Degrees.evaluate u t c g a (degreeInput G)
  let q := fun _ : N ≤ n => Result.mk x.value.2 x.safe x.work
  have hq (hn : N ≤ n) :
      (q hn).safe ∧ (q hn).value = GraphSweep.rows S g a G ∧ (q hn).work ≤ A*(n+0+1)^D := by
    obtain ⟨h₁,h₂,_,h₃,_⟩ := hN n hn G g a
    exact ⟨h₁,h₃,h₂⟩
  obtain ⟨h₁,h₂,h₃⟩ := bound N n 0 D [] q _ hq
  have he : r.value = (if N ≤ n then GraphSweep.rows S g a G else []) := h₂
  refine ⟨h₁,h₃,he,fun hn => ?_⟩
  rw [he,ite_eq_left hn]
  exact ⟨UniformCandidate.rows_length S g a G, UniformCandidate.rows_spec S g a G⟩

end GraphClustering.UniformTotal
end
