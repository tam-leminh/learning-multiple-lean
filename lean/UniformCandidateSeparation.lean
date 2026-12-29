module

public import UniformSweep

/-! An explicit comparison tree for the ordered thinning pass. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open NetEval CandidateNet.Work

variable {ℓ : ℕ}

abbrev PairCode (ℓ : ℕ) := Expr (CompareSlot ℓ)
abbrev Check (ℓ : ℕ) := CompareSlot ℓ × CompareSlot ℓ

def comparisons (ℓ : ℕ) : List (Check ℓ) :=
  ((List.finRange ℓ).map fun i => (.leftQ i,.rightQ i)) ++
  ((List.finRange ℓ).map fun i => (.leftR i,.rightR i)) ++ [(.leftT,.rightT)]

def far : List (Check ℓ) → PairCode ℓ
  | [] => .zero
  | (a,b) :: xs =>
    let d := Expr.sub (.var a) (.var b)
    let ad := Expr.branch .zero d d (.sub .zero d)
    .branch ad (.var .radius) (far xs) .one

def separation (ℓ : ℕ) := far (comparisons ℓ)

theorem far_safe (xs : List (Check ℓ)) (x : CompareSlot ℓ → ℝ) :
    (far xs).safe x := by
  induction xs with
  | nil => trivial
  | cons a xs ih => simp [far,Expr.safe,ih]

theorem far_test (xs : List (Check ℓ)) (x : CompareSlot ℓ → ℝ) :
    1 ≤ (far xs).eval x ↔ ¬ ∀ q ∈ xs, |x q.1 - x q.2| ≤ x .radius := by
  induction xs with
  | nil => simp [far,Expr.eval]
  | cons q xs ih =>
    rcases q with ⟨a,b⟩
    have ha (y : ℝ) : (if 0 ≤ y then y else 0 - y) = |y| := by
      split
      · exact (abs_of_nonneg ‹_›).symm
      · rw [zero_sub,abs_of_neg (lt_of_not_ge ‹_›)]
    rw [List.forall_mem_cons]
    change (1 ≤ if (if 0 ≤ x a - x b then x a - x b else 0 - (x a - x b)) ≤ x .radius
      then (far xs).eval x else 1) ↔ ¬ (|x a - x b| ≤ x .radius ∧ _)
    rw [ha]
    split
    · rename_i h
      simp [ih,h]
    · rename_i h
      simp [h]

theorem separates (ℓ : ℕ) : Separates (separation ℓ) := by
  intro z hz
  refine ⟨far_safe _ _,?_⟩
  rw [separation,far_test,← not_le,Prod.dist_eq,Prod.dist_eq (x := z.2.1.2),
    max_le_iff,max_le_iff,dist_pi_le_iff hz,dist_pi_le_iff hz]
  apply not_congr
  simp only [comparisons,List.forall_mem_append,List.forall_mem_map,List.mem_finRange,
    List.forall_mem_singleton,true_implies,pairEnv,Real.dist_eq,and_assoc]

end GraphClustering.UniformCandidate
