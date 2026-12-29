module

public import GraphApproxInput

/-! Scale data and diagram bounds for a fixed set of draws shared by the candidates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphApprox

open Degree LocalLaw PairTest CandidateNet Inference Matrix GraphInputs

variable {ℓ n p m R : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}
variable {colors : Colors n B₂ R}

def Control.data (h : Control F B₁ B₂ P ξ v w colors l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) : Cycle.ScaleData n p :=
  ⟨H F B₂ colors v e, H F B₂ colors v P.triple, X v, direction w, P.ν, P.strength.le,
    h.symm e ξ (.inr ⟨rfl,he⟩), h.symm P.triple P.η (.inl ⟨rfl,rfl⟩),
    h.second e ξ (.inr ⟨rfl,he⟩), h.second P.triple P.η (.inl ⟨rfl,rfl⟩)⟩

theorem Control.accurate (h : Control F B₁ B₂ P ξ v w colors l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) :
    (h.data e he).Accurate (affinity P ξ e) (√l) (K * Path.scale n) := by
  refine ⟨h.signal e ξ (.inr ⟨rfl,he⟩), ?_⟩
  rw [affinity, real_inner_comm]
  exact h.mixed e ξ _ _ (.inr ⟨rfl,he⟩) (.inl ⟨rfl,rfl⟩)

section Family

variable {draws : Fin m → Colors n B₂ R} {vs : Fin m → Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

def family (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) (draws i) l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) : Fin m → Cycle.ScaleData n p :=
  fun i => (h i).data e he

theorem hyp (h : ∀ i, Control F B₁ B₂ P ξ (vs i) (ws i) (draws i) l K) (e : Triple ℓ)
    (he : Valid ξ (F.weak/2) F.strong B₁ e) (j r : ℕ) (i : Fin m × Bool) :
    Cycle.Diag.Hyp (4^j) K (log n) (Cycle.ScaleData.coordinates (4^r) (family h e he) i) := by
  rcases i with ⟨i, b⟩
  have hK := (h i).large
  have hK' := zero_le_one.trans hK
  have hl : 0 ≤ log n := Real.log_natCast_nonneg n
  have he' : Entry F B₁ P ξ ξ e := .inr ⟨rfl,he⟩
  have ht : Entry F B₁ P ξ P.η P.triple := .inl ⟨rfl,rfl⟩
  cases b
  · simp only [Cycle.ScaleData.coordinates, Bool.false_eq_true, ↓reduceIte]
    constructor
    · rw [Fintype.card_fin]; exact (h i).second _ _ ht
    · rw [Fintype.card_fin]; exact (h i).fourth _ _ ht
    · exact hK'
    · simp [hK']
    · simp [hK']
    · simpa using mul_nonneg hK' hl
    · simp only [Cycle.Coordinate.level, Cycle.signal, zero_mul, abs_zero]
      positivity
    · intro k _
      simp only [Cycle.throughOrder]
      split <;> simp [hK,hK']
  · simp only [Cycle.ScaleData.coordinates, ↓reduceIte]
    constructor
    · rw [Fintype.card_fin]; exact (h i).second _ _ he'
    · rw [Fintype.card_fin]; exact (h i).fourth _ _ he'
    · exact (h i).nu
    · exact (h i).x
    · exact (h i).u
    · exact (h i).hx _ _ he'
    · rw [Fintype.card_fin, neg_div]; exact (h i).level _ _ he'
    · intro k _
      simpa using hK

end Family

end GraphClustering.GraphApprox
end
