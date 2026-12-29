module

public import UniformExpr

/-! Constructing the interpolation table without an inverse-matrix oracle. -/

@[expose] public section
namespace GraphClustering.Uniform.Interpolation
open Polynomial GraphClustering.Cycle.Compute

/-- Row i+1 uses only row i. The skipped node is z. -/
def instruction {r : ℕ} (z i j : Fin (r+1)) : Expr (Fin (r+1)) :=
  if i = z then .var j
  else .div (.sub (if j.val = 0 then .nat 0 else .var ⟨j.val-1,by omega⟩)
              (.mul (.var j) (.nat i.val))) (.sub (.nat z.val) (.nat i.val))

def initial {r : ℕ} (j : Fin (r+1)) : Expr (Fin (r+1)) :=
  if j.val = 0 then .one else .nat 0

noncomputable def basis (z : ℕ) : ℕ → Polynomial ℝ
  | 0 => 1
  | i+1 => if i = z then basis z i else
      (basis z i * X - basis z i * C (i:ℝ)) * C ((z:ℝ)-i)⁻¹

theorem basis_degree (z k : ℕ) : (basis z k).natDegree ≤ if z < k then k-1 else k := by
  induction k with
  | zero => simp [basis]
  | succ k ih =>
    rw [basis]
    split
    · split_ifs at * <;> omega
    refine (natDegree_mul_le).trans ?_
    rw [natDegree_C,add_zero]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by rw [natDegree_X]; split_ifs at * <;> omega)
    · exact natDegree_mul_le.trans (by rw [natDegree_C]; split_ifs at * <;> omega)

theorem basis_value (z k t : ℕ) (ht : t < k ∨ t = z) :
    (basis z k).eval (t:ℝ) = if t = z then 1 else 0 := by
  induction k with
  | zero => simp [basis,show t = z by omega]
  | succ k ih =>
    rw [basis]
    split
    · exact ih (by omega)
    rw [eval_mul,eval_sub,eval_mul,eval_mul,eval_X,eval_C,eval_C]
    by_cases he : t = k
    · subst t
      simp_all
    rw [ih (by omega)]
    split
    · subst t
      have : (z:ℝ)-k ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast he)
      simp [mul_inv_cancel₀ this]
    · ring

theorem coefficient (r m : ℕ) (z : Fin (r+1)) :
    (basis z.val (r+1)).coeff m = weights r m z := by
  have hd := basis_degree z.val (r+1)
  rw [ite_eq_left z.isLt,Nat.add_sub_cancel] at hd
  rw [← weights_coeff m _ hd,Finset.sum_eq_single z]
  · rw [basis_value _ _ _ (Or.inr rfl),ite_eq_left rfl,mul_one]
  · intro x _ hx
    rw [basis_value _ _ _ (Or.inl x.isLt),ite_eq_right (mt Fin.ext hx),mul_zero]
  · simp

variable {r : ℕ}

theorem safe (z i j : Fin (r+1)) (x : Fin (r+1) → ℝ) :
    Expr.safe x (instruction z i j) := by
  unfold instruction
  split
  · exact True.intro
  next hi =>
    have h : (z.val : ℝ) ≠ i.val := by exact_mod_cast (mt Fin.ext (Ne.symm hi))
    split <;> exact ⟨⟨True.intro,True.intro,True.intro⟩,⟨True.intro,True.intro⟩,sub_ne_zero.mpr h⟩

theorem instruction_cost (z i j : Fin (r+1)) :
    (instruction z i j).cost ≤ 3*r+10 := by
  unfold instruction
  split_ifs <;> simp only [Expr.cost] <;> omega

end GraphClustering.Uniform.Interpolation
