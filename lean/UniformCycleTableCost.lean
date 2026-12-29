module

public import UniformCycleTable

/-! Polynomial bounds for every expression, an entire row, and the full generated table. -/

@[expose] public section
section
namespace GraphClustering.Cycle.Compute

open Finset Matrix GraphClustering.Uniform
namespace FeatureProgram

variable {k B : ℕ}


theorem cost_first (z : Index 1) (hB : 10 ≤ B) : (first z).cost ≤ B^25 :=
  cost_advanceExpr (σ := Feature) (k := 0) (fun _ => .one) none z hB
    (by omega) (by simp [Feature]) (fun _ => le_rfl)

theorem cost_shift (a b : Bool) (z : Index (k+1)) (hB : 10 ≤ B) (hk : k+3 ≤ B) :
    (shift k a b z).cost ≤ B^25 :=
  cost_advanceExpr (k := k) Expr.var (some (true,a,b)) z hB
    (by omega) (by simp) (fun _ => le_rfl)

theorem cost_fromTemp (p : Option (Bool × Bool)) (i : Feature) (z : Index (k+2))
    (hB : 10 ≤ B) (hk : k+3 ≤ B) : (fromTemp k p i z).cost ≤ B^25 :=
  cost_advanceExpr (k := k+1) (fun j => Expr.var (p,j)) i z hB hk
    (by simp [Feature]) (fun _ => le_rfl)

theorem cost_next (z : Index (k+2)) (hB : 10 ≤ B) (hk : k+3 ≤ B) :
    (next k z).cost ≤ B^26 := by
  have h (a b : Bool) := cost_fromTemp (some (a,b)) (some (false,a,b)) z hB hk
  have h₀ := cost_fromTemp none none z hB hk
  have h₁ := h true true
  have h₂ := h true false
  have h₃ := h false true
  have h₄ := h false false
  have h₅ : 10 * B^25 ≤ B^26 := by rw [pow_succ' B 25]; gcongr
  have h₆ : B ≤ B^25 := by simpa using Nat.pow_le_pow_right (show 0 < B by omega) (by decide : 1 ≤ 25)
  simp only [next,Expr.cost,Expr.sumList]
  omega

theorem rowCost_bound {α : Type} (f : Row k α) (hB : 10 ≤ B) (hk : k+1 ≤ B)
    (hc : ∀ z, (f z).cost ≤ B^26) : rowCost f ≤ B^36 := by
  have aux (l : List (Index k)) :
      (l.map fun z => (f z).cost + 1).sum ≤ l.length * B^27 := by
    induction l with
    | nil => simp
    | cons z l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm (l.length * _)]
      refine Nat.add_le_add ?_ ih
      have h₁ : 10 * B^26 ≤ B^27 := by rw [pow_succ' B 26]; gcongr
      have h₂ : 1 ≤ B^26 := one_le_pow₀ (by omega)
      have := hc z
      omega
  refine (aux (destinations k)).trans ?_
  rw [destinations_card,show B^36 = B^9 * B^27 from pow_add _ 9 27]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk _)

theorem cost_stages (k : ℕ) (hB : 10 ≤ B) (hk : k+2 ≤ B) :
    (generate k).cost ≤ (k+1) * (5 * B^36) := by
  have hmono : B^25 ≤ B^26 := Nat.pow_le_pow_right (by omega) (by decide)
  induction k with
  | zero =>
    rw [generate,Plan.cost]
    have ha := rowCost_bound (k := 0) (α := Empty) (fun _ => .one) hB (by omega)
      (fun _ => show 1 ≤ B^26 from one_le_pow₀ (by omega))
    have hb := rowCost_bound first hB (by omega) (fun z => (cost_first z hB).trans hmono)
    omega
  | succ k ih =>
    rw [generate,Plan.cost,Nat.succ_mul (k+1)]
    have hp := ih (by omega)
    have h (a b : Bool) := rowCost_bound (shift k a b) hB (by omega)
      (fun z => (cost_shift a b z hB hk).trans hmono)
    have h₁ := h true true
    have h₂ := h true false
    have h₃ := h false true
    have h₄ := h false false
    have ho := rowCost_bound (next k) hB hk (fun z => cost_next z hB hk)
    omega

theorem generate_cost (k : ℕ) (hB : 10 ≤ B) (hk : k+2 ≤ B) :
    (generate k).cost ≤ B^38 := by
  refine (cost_stages k hB hk).trans ?_
  rw [pow_succ' B 37,pow_succ' B 36]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))

/-- Live designated results at an update, counting both previous rows,
the four temporary rows and the output row. -/
def live (k : ℕ) := (destinations k).length + 5 * (destinations (k+1)).length +
  (destinations (k+2)).length

theorem live_le (k : ℕ) (hk : k+3 ≤ B) : live k ≤ 7*B^9 := by
  simp only [live,destinations_card]
  have h₀ := Nat.pow_le_pow_left (by omega : k+1 ≤ B) 9
  have h₁ := Nat.pow_le_pow_left (by omega : k+1+1 ≤ B) 9
  have h₂ := Nat.pow_le_pow_left (by omega : k+2+1 ≤ B) 9
  omega

theorem generate_bound (k : ℕ) :
    (generate k).safe ∧ (generate k).eval.1 = featureWeights k ∧
      (generate k).cost ≤ (k+10)^38 :=
  ⟨generate_safe k,generate_weights k,generate_cost k (by omega) (by omega)⟩

end FeatureProgram

end GraphClustering.Cycle.Compute
end
