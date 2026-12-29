module

public import UniformDyadicBase
public import TrialBase

/-! Final probe comparison. The two size counters and threshold register
come from the trial threshold program. The block generator uses only
natural arithmetic. The score array has one entry for each probe round. -/

@[expose] public section
namespace GraphClustering.UniformProbe
open Finset NetEval UniformDyadic TrialSearch

variable {n : ℕ}

def blockExpr (n w j : ℕ) : Expr (Fin n) :=
  sumExpr n (fun i =>
    if i.val ∈ Ico (j*w) ((j+1)*w) then .var i else .zero)

def blocks (n u w : ℕ) : List (Expr (Fin n)) :=
  (List.range (min n u / w)).map (blockExpr n w)

def blockWork (l : List (Expr (Fin n))) : ℕ :=
  (l.map fun a => a.ops + 2).sum + 1

def blockBudget (n : ℕ) := n*(n*2+3) + 1

noncomputable def accept (l : List (Expr (Fin n))) (b : ℝ) (x : Fin n → ℝ) : Bool :=
  l.any fun a => decide (b < a.eval x)

theorem block_safe (x : Fin n → ℝ) (u w : ℕ) :
    ∀ a ∈ blocks n u w, a.safe x := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  apply sumExpr_safe
  intro i
  split <;> trivial

theorem blockWork_le (n u w : ℕ) : blockWork (blocks n u w) ≤ blockBudget n := by
  have hc (j : ℕ) : (blockExpr n w j).ops + 2 ≤ n*2+3 := by
    have h : (blockExpr n w j).ops ≤ n*(1+1)+1 :=
      sumExpr_ops (a := 1) (fun _ => by split <;> exact le_rfl)
    omega
  have h (l : List ℕ) :
      ((l.map (blockExpr n w)).map fun a => a.ops + 2).sum ≤ l.length * (n*2+3) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        Nat.add_comm _ (n*2+3)]
      exact Nat.add_le_add (hc i) ih
  refine Nat.add_le_add_right ((h _).trans (Nat.mul_le_mul_right _ ?_)) _
  rw [List.length_range]
  exact (Nat.div_le_self _ _).trans (min_le_left _ _)

theorem blockExpr_eval (f : ℕ → ℝ) (x : Fin n → ℝ) (hx : ∀ i, x i = f i.val)
    (w j : ℕ) (hj : (j+1)*w ≤ n) :
    (blockExpr n w j).eval x = ∑ i ∈ Ico (j*w) ((j+1)*w), f i := by
  rw [blockExpr,sumExpr_eval]
  simp only [apply_ite (Expr.eval _),Expr.eval,hx,← sum_filter]
  refine sum_bij (fun i _ => i.val) (fun i hi => (mem_filter.mp hi).2)
    (fun _ _ _ _ hi => Fin.ext hi) ?_ (fun _ _ => rfl)
  intro i hi
  exact ⟨⟨i,(mem_Ico.mp hi).2.trans_le hj⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩

theorem accept_iff (f : ℕ → ℝ) (x : Fin n → ℝ) (hx : ∀ i, x i = f i.val)
    (b : ℝ) (u w : ℕ) (hu : u ≤ n) :
    accept (blocks n u w) b x = true ↔
      ∃ j ∈ range (u / w), b < ∑ i ∈ Ico (j*w) ((j+1)*w), f i := by
  simp only [accept,blocks,min_eq_right hu,List.any_eq_true,List.mem_map,
    List.mem_range,decide_eq_true_eq,mem_range]
  have h (j : ℕ) (hj : j < u / w) : (j+1)*w ≤ n :=
    (Nat.mul_le_mul_right w hj).trans ((Nat.div_mul_le_self _ _).trans hu)
  constructor
  · rintro ⟨_,⟨j,hj,rfl⟩,ht⟩
    exact ⟨j,hj,by rwa [← blockExpr_eval f x hx _ _ (h j hj)]⟩
  · rintro ⟨j,hj,ht⟩
    exact ⟨_,⟨j,hj,rfl⟩,by rwa [blockExpr_eval f x hx _ _ (h j hj)]⟩

/-- Widths exceeding the whole query budget contribute no blocks. -/
theorem accept_capped (f : ℕ → ℝ) (x : Fin n → ℝ) (hx : ∀ i, x i = f i.val)
    (b : ℕ → ℝ) (u w : ℕ) (hu : u ≤ n) :
    accept (blocks n (min n u) (min (n+1) w)) (b (min (n+1) w)) x = true ↔
      ∃ j ∈ range (u / w), b w < ∑ i ∈ Ico (j*w) ((j+1)*w), f i := by
  rw [min_eq_right hu,accept_iff f x hx _ _ _ hu]
  by_cases h : w ≤ n+1
  · rw [min_eq_right h]
  rw [min_eq_left (by omega : n+1 ≤ w),Nat.div_eq_of_lt (by omega : u < n+1),
    Nat.div_eq_of_lt (by omega : u < w)]
  simp

end GraphClustering.UniformProbe
