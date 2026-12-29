module

public import InferenceCount
public import InferenceClass

/-! Theorem 2(ii) on arbitrary admissible degree and interaction classes. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Inference

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem Shared.same {Q : Population ℓ} (hq : Shared P g a u Q) : Q.η = P.η := by
  simp only [Population.η,hq.masses,hq.degree,hq.propensities]

theorem Shared.atLevel {C : Classes ℓ} {Q : Population ℓ} {E : Param ℓ}
    (hE : E ∈ C.support) (hp : P.η = E) (hq : Shared P g (C.lower E) (C.upper E) Q) :
    Q ∈ C.atLevel 1 := by
  change Q.η ∈ C.support ∧ |Q.τ| ∈ Set.Icc (C.lower Q.η) (C.upper Q.η) ∧ _
  rw [hq.same,hp]
  exact ⟨hE,⟨hq.range.1.le,hq.range.2.le⟩,hq.boundary.2⟩

/-- Theorem 2(ii). Fix any admissible degree mixture and any choice of the three
known parameters. A single prior on the resulting boundary class works for
all smaller sample counts, aspect ratios and randomized estimator sequences. -/
theorem theorem2_ii_at (C : Classes ℓ) {E : Param ℓ} (hE : E ∈ C.support) (g : Given) :
    ∃ (i j : Fin ℓ) (_ : i < j) (z : Point i j g) (r : ℝ)
      (P : Population ℓ) (θ : Point i j g → Population ℓ),
      0 < r ∧ IsProbabilityMeasure (uniform z r) ∧ P.η = E ∧
      (∀ x, θ x ∈ C.atLevel 1 ∧ Shared P g (C.lower E) (C.upper E) (θ x)) ∧
      Necessary ℓ g (uniform z r) θ := by
  have hsize := C.size
  let _ : NeZero ℓ := ⟨by omega⟩
  let i : Fin ℓ := ⟨0, by omega⟩
  let j : Fin ℓ := ⟨1, by omega⟩
  have hij : i < j := by show (0:ℕ) < 1; decide
  obtain ⟨P,hp,hlo,hhi,hb⟩ := C.interior hE
  obtain ⟨z,r,K,h,hm,hs,hn⟩ := count_region hij g
    (C.weak_pos.trans_le (C.start E hE)) hlo hhi
    ((C.stop E hE).trans_lt C.strong_lt) hb (U := Set.univ) univ_mem
  exact ⟨i,j,hij,z,r,P,h.pop 1,h.radius,hm,hp,
    fun x => ⟨(hs x).atLevel hE hp,hs x⟩,hn⟩

def PriorFailure (C : Classes ℓ) (g : Given) : Prop :=
  ∃ (i j : Fin ℓ) (z : Point i j g) (r : ℝ) (P : Population ℓ)
    (θ : Point i j g → Population ℓ),
    0 < r ∧ IsProbabilityMeasure (uniform z r) ∧
    (∀ x, θ x ∈ C.atLevel 1 ∧ Shared P g (C.lower P.η) (C.upper P.η) (θ x)) ∧
    Necessary ℓ g (uniform z r) θ

theorem theorem2_ii (C : Classes ℓ) (g : Given) : PriorFailure C g := by
  obtain ⟨E,hE⟩ := C.nonempty
  obtain ⟨i,j,_,z,r,P,θ,hr,hm,hp,hθ,hn⟩ := theorem2_ii_at C hE g
  exact ⟨i,j,z,r,P,θ,hr,hm,by rw [hp]; exact hθ,hn⟩

end GraphClustering.Inference
end
