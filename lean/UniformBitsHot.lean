module

public import UniformBitsExpr

/-! Field expressions for the exact binary rejection sampler. Every static
word comparison uses the executable inverse of the little-endian codec. -/

@[expose] public section
open Finset
namespace GraphClustering.UniformBits
open GraphSample
variable {j k n m L R T : ℕ}
open GraphClustering.Uniform
open Path.Color (Trial hot bit)
variable {ι : Type}

def bitTest (i : ι) (b : Bool) : Expr ι :=
  if b then .var i else .sub .one (.var i)

def wordTest : {k : ℕ} → (Fin k → ι) → (Fin k → Bool) → Expr ι
  | 0, _, _ => .one
  | k+1, f, w => .mul (bitTest (f 0) (w 0)) (wordTest (k := k) (Fin.tail f) (Fin.tail w))

theorem bitTest_eval (x : ι → ℝ) (i : ι) (a b : Bool) (h : x i = bit a) :
    (bitTest i b).eval x = hot a b := by
  cases a <;> cases b <;> simp [bitTest,Expr.eval,h,hot,bit]

theorem wordTest_eval (x : ι → ℝ) (f : Fin k → ι) (z w : Fin k → Bool)
    (h : ∀ i, x (f i) = bit (z i)) :
    (wordTest f w).eval x = hot z w := by
  induction k with
  | zero =>
    have hz : z = w := funext fun i => Fin.elim0 i
    simp [wordTest,Expr.eval,hot,hz]
  | succ k ih =>
    rw [wordTest,Expr.eval,bitTest_eval x _ _ _ (h 0),
      ih (Fin.tail f) (Fin.tail z) _ (fun i => h i.succ)]
    have hz : z = w ↔ z 0 = w 0 ∧ Fin.tail z = Fin.tail w := by
      refine ⟨fun e => by rw [e]; simp,fun ⟨ha,hb⟩ => ?_⟩
      exact funext fun i => Fin.cases ha (fun j => congrFun hb j) i
    simp only [hot,hz]
    split_ifs <;> simp_all

theorem wordTest_safe (x : ι → ℝ) (f : Fin k → ι) (w : Fin k → Bool) :
    (wordTest f w).safe x := by
  induction k with
  | zero => trivial
  | succ k ih =>
    refine ⟨?_,ih _ _⟩
    cases w 0 <;> simp [bitTest,Expr.safe]

theorem wordTest_cost (f : Fin k → ι) (w : Fin k → Bool) :
    (wordTest f w).cost ≤ 4*k+1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hh := ih (Fin.tail f) (Fin.tail w)
    rw [wordTest,Expr.cost]
    cases w 0 <;> simp only [bitTest,ite_true,Bool.false_eq_true,ite_false,Expr.cost] <;> omega

def accepted (j : ℕ) (f : Fin (Path.Color.width j) → ι) (a : Fin (j+1)) : Expr ι :=
  wordTest (k := width j) (fun i => f (Fin.cast (width_eq j) i)) (digits (width j) a)

theorem accepted_eval (x : ι → ℝ) (f : Fin (Path.Color.width j) → ι)
    (z : Path.Color.Word j) (a : Fin (j+1)) (h : ∀ i, x (f i) = bit (z i)) :
    (accepted j f a).eval x = hot (wordCode j z) (.inl a) := by
  rw [accepted,wordTest_eval _ _ (fun i => z (Fin.cast (width_eq j) i)) _ (fun _ => h _)]
  have he : (fun i => z (Fin.cast (width_eq j) i)) = digits (width j) a ↔
      wordCode j z = .inl a := by
    rw [← Equiv.eq_symm_apply]
    change _ ↔ z = writeWord j a
    refine ⟨fun hz => funext fun i => ?_,fun hz => ?_⟩
    · have hh := congrFun hz (Fin.cast (width_eq j).symm i)
      simpa [writeWord] using hh
    · simp [hz,writeWord]
  simp only [hot,he]

theorem accepted_cost (j : ℕ) (f : Fin (Path.Color.width j) → ι) (a : Fin (j+1)) :
    (accepted j f a).cost ≤ 4*j+1 :=
  (wordTest_cost _ _).trans (by have := width_le j; omega)

def totalExpr : {k : ℕ} → (Fin k → Expr ι) → Expr ι
  | 0, _ => .nat 0
  | k+1, f => .add (f 0) (totalExpr (k := k) (Fin.tail f))

theorem totalExpr_eval (x : ι → ℝ) (f : Fin k → Expr ι) :
    (totalExpr f).eval x = ∑ i, (f i).eval x := by
  induction k with
  | zero => simp [totalExpr,Expr.eval]
  | succ k ih =>
    rw [totalExpr,Expr.eval,ih,Fin.sum_univ_succ]
    rfl

theorem totalExpr_cost (f : Fin k → Expr ι) {B : ℕ} (hb : ∀ i, (f i).cost ≤ B) :
    (totalExpr f).cost ≤ 1+k*(B+1) := by
  induction k with
  | zero => simp [totalExpr,Expr.cost]
  | succ k ih =>
    rw [totalExpr,Expr.cost,Nat.succ_mul]
    have := ih (Fin.tail f) (fun i => hb i.succ)
    have := hb 0
    omega

theorem totalExpr_safe (x : ι → ℝ) (f : Fin k → Expr ι) (h : ∀ i, (f i).safe x) :
    (totalExpr f).safe x := by
  induction k with
  | zero => trivial
  | succ k ih => exact ⟨h 0,ih (Fin.tail f) (fun i => h i.succ)⟩

end GraphClustering.UniformBits
