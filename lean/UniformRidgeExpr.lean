module

public import UniformRidge
public import UniformExpr

/-! Charged expressions for one degree elevation. All integer nodes,
powers and interpolation coefficients are included in the operation count. -/

@[expose] public section
open Finset GraphClustering.Uniform
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {ι σ : Type} [Fintype σ] [DecidableEq σ] {k B : ℕ}

/-- A bounded sum over the explicitly enumerated integer nodes. -/
def nodeSum {n : ℕ} (f : Fin n → Expr ι) := Expr.sumList f (List.finRange n)

theorem eval_nodeSum {n : ℕ} (f : Fin n → Expr ι) (x : ι → ℝ) :
    Expr.eval x (nodeSum f) = ∑ i, Expr.eval x (f i) := by
  rw [nodeSum,Expr.eval_sumList,← List.sum_toFinset _ (List.nodup_finRange _)]
  simp

theorem safe_nodeSum {n : ℕ} (f : Fin n → Expr ι) (x : ι → ℝ) :
    Expr.safe x (nodeSum f) ↔ ∀ i, Expr.safe x (f i) := by
  simp [nodeSum]

theorem cost_nodeSum {n : ℕ} (f : Fin n → Expr ι) (h : ∀ i, Expr.cost (f i) ≤ B) :
    Expr.cost (nodeSum f) ≤ 1+n*(B+1) := by
  simpa [nodeSum] using Expr.cost_sumList f h (List.finRange n)

variable [Ordered σ]

/-- The interpolation basis product after the coordinate perturbation. -/
def gridBasisExpr (v : σ → Fin (k+1)) (i : σ) (t : Fin (k+1+1)) (z : σ → Fin (k+1+1)) :
    Expr ι :=
  Expr.prod fun j => nodeSum fun m : Fin (k+1+1) =>
    .mul (.weight (k+1) m.val (z j))
      (.pow (.nat ((v j).val + if j = i then t.val else 0)) m.val)

def advanceExpr (w : (σ → Fin (k+1)) → Expr ι) (i : σ) (z : σ → Fin (k+1+1)) : Expr ι :=
  .div (Expr.sum fun v => .mul (w v) (nodeSum fun t : Fin (k+1+1) =>
    .mul (.weight (k+1) 1 t) (gridBasisExpr v i t z))) (.nat (k+1))

theorem eval_gridBasisExpr (v : σ → Fin (k+1)) (i : σ) (t : Fin (k+1+1))
    (z : σ → Fin (k+1+1)) (x : ι → ℝ) :
    Expr.eval x (gridBasisExpr v i t z) = basisValue (bump (node v) i t.val) z := by
  simp only [gridBasisExpr,Expr.eval_prod,eval_nodeSum,Expr.eval,basisValue,bump,node,
    Nat.cast_add,Nat.cast_ite,Nat.cast_zero]
  refine prod_congr rfl fun j _ => ?_
  rw [Finset.sum_range]

theorem eval_advanceExpr (w : (σ → Fin (k+1)) → Expr ι) (i : σ) (z : σ → Fin (k+1+1))
    (x : ι → ℝ) :
    Expr.eval x (advanceExpr w i z) = advance (fun v => Expr.eval x (w v)) i z := by
  simp only [advanceExpr,advance,Expr.eval,Expr.eval_sum,eval_nodeSum,eval_gridBasisExpr,Nat.cast_succ]

theorem safe_advanceExpr (w : (σ → Fin (k+1)) → Expr ι) (i : σ) (z : σ → Fin (k+1+1))
    (x : ι → ℝ) (hw : ∀ v, Expr.safe x (w v)) : Expr.safe x (advanceExpr w i z) := by
  simp [advanceExpr,Expr.safe,Expr.eval,gridBasisExpr,hw,safe_nodeSum]
  exact ne_of_gt (by positivity)

private theorem powBudget {a b n : ℕ} (hB : 10 ≤ B) (h : n ≤ B^a) :
    1+n*(B^b+B^b+1+1) ≤ B^(a+b+1) := by
  have h₁ : 1 ≤ B^a := one_le_pow₀ (by omega)
  have h₂ : 1 ≤ B^b := one_le_pow₀ (by omega)
  rw [pow_succ,pow_add,mul_assoc]
  refine le_trans (b := B^a + B^a*(B^b+B^b+1+1)) (by gcongr) ?_
  calc
    _ = B^a * (1 + (B^b+B^b+1+1)) := by ring
    _ ≤ B^a * (B^b * B) := by
      apply Nat.mul_le_mul_left
      have := Nat.mul_le_mul_left (B^b) hB
      omega

private theorem powMono (hB : 10 ≤ B) {m n : ℕ} (h : m ≤ n) : B^m ≤ B^n :=
  Nat.pow_le_pow_right (by omega) h

private theorem weightBudget (hB : 10 ≤ B) (hk : k+2 ≤ B) : (k+1+2)^5 ≤ B^7 := by
  have h₁ : 32 ≤ B^2 := (by norm_num : 32 ≤ 10^2).trans (by gcongr)
  calc
    _ ≤ (B*2)^5 := Nat.pow_le_pow_left (by omega) _
    _ = B^5*32 := by norm_num [mul_pow]
    _ ≤ B^5*B^2 := by gcongr
    _ = _ := (pow_add _ _ _).symm

private theorem costGrid (v : σ → Fin (k+1)) (i : σ) (t : Fin (k+1+1))
    (z : σ → Fin (k+1+1)) (hB : 10 ≤ B) (hk : k+2 ≤ B) (hσ : Fintype.card σ ≤ 9) :
    Expr.cost (gridBasisExpr (ι := ι) v i t z) ≤ B^11 := by
  refine le_trans (Expr.cost_prod _ (B := B^9+B^9+1) ?_)
    (powBudget (a := 1) (b := 9) hB (by rw [pow_one]; omega))
  intro j
  refine le_trans (cost_nodeSum _ (B := B^7+B^7+1) ?_)
    ((powBudget (a := 1) (b := 7) hB (by rw [pow_one]; exact hk)).trans (by change B^9 ≤ _; omega))
  intro m
  simp only [Expr.cost]
  refine Nat.add_le_add (Nat.add_le_add (weightBudget hB hk) ?_) le_rfl
  have hv := (v j).isLt
  have ht := t.isLt
  have hm := m.isLt
  have hu : 10*B ≤ B^2 := by rw [sq]; gcongr
  have he := powMono hB (by decide : 2 ≤ 7)
  split <;> omega

/-- Cost per output entry, charging every integer and each interpolation
weight, even when identical coefficients occur repeatedly. -/
theorem cost_advanceExpr (w : (σ → Fin (k+1)) → Expr ι) (i : σ) (z : σ → Fin (k+1+1))
    {B : ℕ} (hB : 10 ≤ B) (hk : k+2 ≤ B) (hσ : Fintype.card σ ≤ 9)
    (hw : ∀ v, Expr.cost (w v) ≤ 1) :
    Expr.cost (advanceExpr w i z) ≤ B^25 := by
  have hcard : Fintype.card (σ → Fin (k+1)) ≤ B^9 := by
    rw [Fintype.card_fun,Fintype.card_fin]
    exact (Nat.pow_le_pow_left (by omega : k+1 ≤ B) _).trans (powMono hB hσ)
  have ho : Expr.cost (Expr.sum fun v => Expr.mul (w v) (nodeSum fun t : Fin (k+1+1) =>
      .mul (.weight (k+1) 1 t) (gridBasisExpr v i t z))) ≤ B^23 := by
    refine le_trans (Expr.cost_sum _ (B := B^13+B^13+1) ?_) (powBudget hB hcard)
    intro v
    rw [Expr.cost]
    refine Nat.add_le_add (Nat.add_le_add ((hw v).trans (one_le_pow₀ (by omega))) ?_) le_rfl
    refine le_trans (cost_nodeSum _ (B := B^11+B^11+1) ?_)
      (powBudget (a := 1) (b := 11) hB (by rw [pow_one]; exact hk))
    intro t
    rw [Expr.cost, Expr.cost]
    exact Nat.add_le_add (Nat.add_le_add ((weightBudget hB hk).trans (powMono hB (by decide)))
      (costGrid v i t z hB hk hσ)) le_rfl
  rw [advanceExpr,Expr.cost,Expr.cost]
  have he := powMono hB (by decide : 1 ≤ 23)
  rw [pow_one] at he
  have ht := powBudget (a := 0) (b := 23) (n := 1) hB (by simp)
  refine le_trans ?_ (ht.trans (powMono hB (by decide : 24 ≤ 25)))
  omega

end GraphClustering.Cycle.Compute
