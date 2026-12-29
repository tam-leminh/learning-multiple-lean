module

public import UniformBitsHot

/-! Execute the first accepted word, returning the default color if all T fail. -/

@[expose] public section
open Finset
namespace GraphClustering.UniformBits
open GraphSample
variable {j k n m L R T : ℕ}
open GraphClustering.Uniform
open Path.Color (Trial hot bit)
variable {ι : Type}

def rejectExpr (j : ℕ) (f : Fin (Path.Color.width j) → ι) : Expr ι :=
  .sub .one (totalExpr (accepted j f))

def drawExpr (j : ℕ) (d a : Fin (j+1)) :
    {T : ℕ} → (Fin T → Fin (Path.Color.width j) → ι) → Expr ι
  | 0, _ => if d = a then .one else .nat 0
  | T+1, f => .add (accepted j (f 0) a)
    (.mul (rejectExpr j (f 0)) (drawExpr j d a (T := T) (Fin.tail f)))

def drawCost (j T : ℕ) := 1 + T * (4*j+6+(j+1)*(4*j+2))

theorem rejectExpr_eval (x : ι → ℝ) (f : Fin (Path.Color.width j) → ι)
    (z : Path.Color.Word j) (h : ∀ i, x (f i) = bit (z i)) :
    (rejectExpr j f).eval x = Sum.elim (fun _ => 0) (fun _ => 1) (wordCode j z) := by
  rw [rejectExpr,Expr.eval,Expr.eval,totalExpr_eval]
  simp_rw [fun a => accepted_eval x f z a h]
  cases wordCode j z <;> simp [hot]

theorem drawExpr_eval (x : ι → ℝ) (f : Fin T → Fin (Path.Color.width j) → ι)
    (z : Trial j T) (d a : Fin (j+1)) (h : ∀ t i, x (f t i) = bit (z t i)) :
    (drawExpr j d a f).eval x = hot (draw z d) a := by
  induction T with
  | zero => by_cases h : d = a <;> simp [drawExpr,draw,hot,h,Expr.eval]
  | succ T ih =>
    rw [drawExpr,Expr.eval,Expr.eval,accepted_eval _ _ _ _ (h 0),rejectExpr_eval _ _ _ (h 0),
      ih (Fin.tail f) (Fin.tail z) (fun t => h t.succ),draw,firstColor]
    cases wordCode j (z 0) <;> simp [hot] <;> split_ifs <;> simp_all

theorem drawExpr_safe (x : ι → ℝ) (f : Fin T → Fin (Path.Color.width j) → ι)
    (d a : Fin (j+1)) : (drawExpr j d a f).safe x := by
  induction T with
  | zero => rw [drawExpr]; split <;> trivial
  | succ T ih =>
    refine ⟨wordTest_safe _ _ _,⟨trivial,totalExpr_safe _ _ (fun _ => wordTest_safe _ _ _)⟩,ih _⟩

theorem drawExpr_cost (f : Fin T → Fin (Path.Color.width j) → ι) (d a : Fin (j+1)) :
    (drawExpr j d a f).cost ≤ drawCost j T := by
  induction T with
  | zero => rw [drawExpr]; split <;> simp [drawCost,Expr.cost]
  | succ T ih =>
    have hu := totalExpr_cost (accepted j (f 0)) (accepted_cost j (f 0))
    rw [Nat.add_assoc (4*j),show (1:ℕ)+1=2 by rfl] at hu
    have hv := accepted_cost j (f 0) a
    have ht := ih (Fin.tail f)
    rw [drawExpr,Expr.cost,Expr.cost,rejectExpr,Expr.cost,Expr.cost]
    rw [drawCost] at ht ⊢
    rw [Nat.succ_mul]
    omega

theorem drawCost_mono (hj : j ≤ L) : drawCost j T ≤ drawCost L T := by
  unfold drawCost
  gcongr

/-- Combined expression cost for every one-hot output of all the samplers. -/
def colorCost (n L R T : ℕ) := L * R * n * (L+1) * drawCost L T

theorem colorCost_bound (f : (k : Fin L) → Fin R → Fin n →
    Fin T → Fin (Path.Color.width (k.val+1)) → ι) :
    (∑ k, ∑ i, ∑ v, ∑ a, (drawExpr (k.val+1) 0 a (f k i v)).cost) ≤
      colorCost n L R T := by
  calc
    _ ≤ ∑ _ : Fin L, ∑ _ : Fin R, ∑ _ : Fin n, (L+1)*drawCost L T := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ => sum_le_sum fun v _ => ?_
      refine le_trans (b := ∑ _ : Fin (k.val+1+1), drawCost L T)
        (sum_le_sum fun a _ => (drawExpr_cost _ _ _).trans (drawCost_mono k.isLt)) ?_
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ k.isLt)
    _ = _ := by simp [colorCost,mul_assoc]

end GraphClustering.UniformBits
