module

public import UniformWeights

/-! Explicit coefficient sweep. Each row reads its predecessor. -/

@[expose] public section
namespace GraphClustering.Uniform.Interpolation
open Polynomial GraphClustering.Cycle.Compute

variable {r : ℕ}

def generate (z : Fin (r+1)) : List (Fin (r+1) → Expr (Fin (r+1))) :=
  initial :: (List.finRange (r+1)).map (instruction z)

noncomputable def step (x : Fin (r+1) → ℝ) (row : Fin (r+1) → Expr (Fin (r+1))) :
    Fin (r+1) → ℝ := fun j => Expr.eval x (row j)

def work (rows : List (Fin (r+1) → Expr (Fin (r+1)))) :=
  (rows.map fun row => ∑ j, (row j).cost).sum

theorem instruction_eval (z i j : Fin (r+1)) :
    Expr.eval (fun k : Fin (r+1) => (basis z.val i.val).coeff k.val) (instruction z i j) =
      (basis z.val (i.val+1)).coeff j.val := by
  rw [basis,instruction]
  by_cases he : i = z
  · rw [ite_eq_left he,ite_eq_left (congrArg Fin.val he)]
    rfl
  rw [ite_eq_right he,ite_eq_right (mt Fin.ext he),coeff_mul_C,coeff_sub,coeff_mul_C]
  split
  next hj =>
    simp only [Expr.eval,hj,coeff_mul_X_zero,Nat.cast_zero,div_eq_mul_inv]
  next hj =>
    have hj' : j.val = j.val - 1 + 1 := by omega
    have hX : (basis z.val i.val * X).coeff j.val =
        (basis z.val i.val).coeff (j.val-1) := by
      rw [hj',coeff_mul_X,Nat.add_sub_cancel]
    simp only [Expr.eval,hX,div_eq_mul_inv]

private theorem prefix_rows (z : Fin (r+1)) (k : ℕ) (hk : k ≤ r+1) :
    (((List.finRange (r+1)).take k).map (instruction z)).foldl step
        (step 0 initial) = fun j => (basis z.val k).coeff j.val := by
  induction k with
  | zero =>
    funext j
    simp [step,initial,basis,Polynomial.coeff_one]
    split <;> simp_all [Expr.eval]
  | succ k ih =>
    rw [List.take_add_one,List.getElem?_eq_getElem (by simp; omega),Option.toList_some,List.map_append,List.foldl_append,
      ih (by omega)]
    simp only [List.map_singleton,List.foldl_cons,List.foldl_nil,List.getElem_finRange]
    funext j
    exact instruction_eval z ⟨k,by omega⟩ j

theorem generate_correct (z m : Fin (r+1)) :
    (generate z).foldl step 0 m = weights r m.val z := by
  have h := prefix_rows z (r+1) le_rfl
  rw [List.take_of_length_le (by simp)] at h
  rw [generate,List.foldl_cons,h]
  exact coefficient r m.val z

theorem generate_safe (z : Fin (r+1)) :
    ∀ row ∈ generate z, ∀ x j, Expr.safe x (row j) := by
  intro row hr x j
  rcases List.mem_cons.mp hr with rfl | h
  · unfold initial
    split <;> exact True.intro
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact safe z i j x

theorem generate_cost (z : Fin (r+1)) : work (generate z) ≤ (r+2)^5 := by
  have hb (row) (hr : row ∈ generate z) (j : Fin (r+1)) : (row j).cost ≤ 3*r+10 := by
    rcases List.mem_cons.mp hr with rfl | h
    · unfold initial
      split <;> simp [Expr.cost]
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact instruction_cost z i j
  have he (rows : List (Fin (r+1) → Expr (Fin (r+1)))) (h : rows ⊆ generate z) :
      work rows ≤ rows.length*((r+1)*(3*r+10)) := by
    induction rows with
    | nil => simp [work]
    | cons a l ih =>
      have hx := ih (List.Subset.trans (by simp) h)
      have hy := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb a (h (by simp)) j)
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hy
      rw [List.length_cons,add_mul,one_mul,add_comm (l.length * _)]
      exact Nat.add_le_add hy hx
  refine (he _ (by exact List.Subset.refl _)).trans ?_
  simp only [generate,List.length_cons,List.length_map,List.length_finRange]
  ring_nf
  omega

end GraphClustering.Uniform.Interpolation
