module

public import NetBall

/-! Deterministic thinning of a finite list at fixed separation. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}


def thin (r : ℝ) : List (Triple ℓ) → Finset (Triple ℓ)
  | [] => ∅
  | x :: xs =>
    let S := thin r xs
    if ∀ y ∈ S, r < dist x y then insert x S else S

omit [NeZero ℓ] in
theorem thin_spec (hr : 0 ≤ r) (xs : List (Triple ℓ)) :
    Separated (thin r xs) r ∧
    (∀ y ∈ thin r xs, y ∈ xs) ∧
    ∀ x ∈ xs, ∃ y ∈ thin r xs, dist x y ≤ r := by
  induction xs with
  | nil => simp [thin,Separated]
  | cons x xs ih =>
    rw [thin]
    dsimp only
    split_ifs with h
    · refine ⟨?_,?_,?_⟩
      · intro e he f hf hd
        rcases mem_insert.mp he with rfl|he' <;> rcases mem_insert.mp hf with rfl|hf'
        · rfl
        · exact False.elim ((h _ hf').not_ge hd)
        · exact False.elim ((h _ he').not_ge ((dist_comm _ _).trans_le hd))
        · exact ih.1 e he' f hf' hd
      · intro y hy
        exact List.mem_cons.mpr ((mem_insert.mp hy).imp id (ih.2.1 y))
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨y,mem_insert_self ..,(dist_self _).trans_le hr⟩
        · obtain ⟨z,hz,hd⟩ := ih.2.2 y hy
          exact ⟨z,mem_insert_of_mem hz,hd⟩
    · refine ⟨ih.1,fun y hy => List.mem_cons_of_mem _ (ih.2.1 y hy),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · push Not at h
        exact h
      exact ih.2.2 y hy

end GraphClustering.CandidateNet
end
