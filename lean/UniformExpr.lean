module

public import UniformOrder

/-! Arithmetic expressions with charged integer constants and an interpolation macro. -/

@[expose] public section
namespace GraphClustering.Uniform
open GraphClustering.Cycle.Compute

inductive Expr (ι : Type)
  | var (i : ι)
  | one
  | nat (n : ℕ)
  | add (a b : Expr ι)
  | sub (a b : Expr ι)
  | mul (a b : Expr ι)
  | div (a b : Expr ι)
  | pow (a : Expr ι) (k : ℕ)
  | weight (r m : ℕ) (z : Fin (r+1))

namespace Expr
variable {ι I : Type}

noncomputable def eval (x : ι → ℝ) : Expr ι → ℝ
  | .var i => x i
  | .one => 1
  | .nat n => n
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .mul a b => eval x a * eval x b
  | .div a b => eval x a / eval x b
  | .pow a k => eval x a ^ k
  | .weight r m z => weights r m z

def cost : Expr ι → ℕ
  | .var _ | .one => 1
  | .nat n => n+1
  | .add a b | .sub a b | .mul a b | .div a b => cost a + cost b + 1
  | .pow a k => cost a + k + 1
  | .weight r _ _ => (r+2)^5

def safe (x : ι → ℝ) : Expr ι → Prop
  | .var _ | .one | .nat _ | .weight .. => True
  | .add a b | .sub a b | .mul a b => safe x a ∧ safe x b
  | .div a b => safe x a ∧ safe x b ∧ eval x b ≠ 0
  | .pow a _ => safe x a


def sumList (f : I → Expr ι) : List I → Expr ι
  | [] => .nat 0
  | i :: l => .add (f i) (sumList f l)

@[simp] theorem eval_sumList (x : ι → ℝ) (f : I → Expr ι) (l : List I) :
    eval x (sumList f l) = (l.map fun i => eval x (f i)).sum := by
  induction l <;> simp [sumList,eval, *]

@[simp] theorem safe_sumList (x : ι → ℝ) (f : I → Expr ι) (l : List I) :
    safe x (sumList f l) ↔ ∀ i ∈ l, safe x (f i) := by
  induction l <;> simp [sumList,safe, *]

theorem cost_sumList {B : ℕ} (f : I → Expr ι) (h : ∀ i, cost (f i) ≤ B) (l : List I) :
    cost (sumList f l) ≤ 1+l.length*(B+1) := by
  induction l with
  | nil => simp [sumList,cost]
  | cons i l ih =>
    simp only [sumList,cost,List.length_cons,add_mul,one_mul]
    have := h i
    omega

def sum [Fintype I] [Ordered I] (f : I → Expr ι) := sumList f (Ordered.items I)

@[simp] theorem eval_sum [Fintype I] [Ordered I] (x : ι → ℝ) (f : I → Expr ι) :
    eval x (sum f) = ∑ i, eval x (f i) := by
  classical
  rw [sum,eval_sumList,← List.sum_toFinset _ (Ordered.nodup _),Ordered.complete]

@[simp] theorem safe_sum [Fintype I] [Ordered I] (x : ι → ℝ) (f : I → Expr ι) :
    safe x (sum f) ↔ ∀ i, safe x (f i) := by simp [sum]

theorem cost_sum [Fintype I] [Ordered I] {B : ℕ} (f : I → Expr ι) (h : ∀ i, cost (f i) ≤ B) :
    cost (sum f) ≤ 1+Fintype.card I*(B+1) := by
  simpa [sum] using cost_sumList f h (Ordered.items I)

def prodList (f : I → Expr ι) : List I → Expr ι
  | [] => .one
  | i :: l => .mul (f i) (prodList f l)

@[simp] theorem eval_prodList (x : ι → ℝ) (f : I → Expr ι) (l : List I) :
    eval x (prodList f l) = (l.map fun i => eval x (f i)).prod := by
  induction l <;> simp [prodList,eval, *]

@[simp] theorem safe_prodList (x : ι → ℝ) (f : I → Expr ι) (l : List I) :
    safe x (prodList f l) ↔ ∀ i ∈ l, safe x (f i) := by
  induction l <;> simp [prodList,safe, *]

theorem cost_prodList {B : ℕ} (f : I → Expr ι) (h : ∀ i, cost (f i) ≤ B) (l : List I) :
    cost (prodList f l) ≤ 1+l.length*(B+1) := by
  induction l with
  | nil => simp [prodList,cost]
  | cons i l ih =>
    simp only [prodList,cost,List.length_cons,add_mul,one_mul]
    have := h i
    omega

def prod [Fintype I] [Ordered I] (f : I → Expr ι) := prodList f (Ordered.items I)

@[simp] theorem eval_prod [Fintype I] [Ordered I] (x : ι → ℝ) (f : I → Expr ι) :
    eval x (prod f) = ∏ i, eval x (f i) := by
  classical
  rw [prod,eval_prodList,← List.prod_toFinset _ (Ordered.nodup _),Ordered.complete]

@[simp] theorem safe_prod [Fintype I] [Ordered I] (x : ι → ℝ) (f : I → Expr ι) :
    safe x (prod f) ↔ ∀ i, safe x (f i) := by simp [prod]

theorem cost_prod [Fintype I] [Ordered I] {B : ℕ} (f : I → Expr ι) (h : ∀ i, cost (f i) ≤ B) :
    cost (prod f) ≤ 1+Fintype.card I*(B+1) := by
  simpa [prod] using cost_prodList f h (Ordered.items I)

end Expr
end GraphClustering.Uniform
