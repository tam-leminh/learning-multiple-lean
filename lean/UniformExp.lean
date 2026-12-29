module

public import UniformExpBase

/-! An explicit arithmetic expression for each mixture mass and posterior
coordinate. The shape of the expression depends only on the dimensions,
precision, requested degree and coordinate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformExp

open NetEval Degree

variable {α : Type*} {ℓ : ℕ}

def sumExpr : (m : ℕ) → (Fin m → Expr α) → Expr α
  | 0, _ => .zero
  | m+1, f => .add (f 0) (sumExpr m (fun j => f j.succ))

theorem eval_sumExpr (ρ : α → ℝ) (m : ℕ) (f : Fin m → Expr α) :
    (sumExpr m f).eval ρ = ∑ i, (f i).eval ρ := by
  induction m with
  | zero => simp [sumExpr, Expr.eval]
  | succ m ih => rw [sumExpr, Expr.eval, ih, Fin.sum_univ_succ]

theorem field_sumExpr {m : ℕ} {f : Fin m → Expr α} (h : ∀ i, (f i).field) :
    (sumExpr m f).field := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨h 0, ih (f := fun i => f i.succ) (fun i => h i.succ)⟩

theorem safe_sumExpr {ρ : α → ℝ} {m : ℕ} {f : Fin m → Expr α} (h : ∀ i, (f i).safe ρ) :
    (sumExpr m f).safe ρ := by
  induction m with
  | zero => trivial
  | succ m ih => exact ⟨h 0, ih (f := fun i => f i.succ) (fun i => h i.succ)⟩

theorem ops_sumExpr {m B : ℕ} {f : Fin m → Expr α} (h : ∀ i, (f i).ops ≤ B) :
    (sumExpr m f).ops ≤ m*(B+1)+1 := by
  induction m with
  | zero => simp [sumExpr, Expr.ops]
  | succ m ih =>
    have hu := ih (f := fun i => f i.succ) (fun i => h i.succ)
    rw [sumExpr, Expr.ops, Nat.add_mul, Nat.one_mul]
    have := h 0
    omega

def weightExpr (n J k : ℕ) (i : Fin ℓ) : Expr (Slot ℓ) :=
  .mul (.var (.weight i)) (phiExpr n J k (.var (.rate i)))

def massExpr (ℓ n J k : ℕ) : Expr (Slot ℓ) :=
  sumExpr ℓ (weightExpr n J k)

def posteriorExpr (n J k : ℕ) (i : Fin ℓ) : Expr (Slot ℓ) :=
  .div (weightExpr n J k i) (massExpr ℓ n J k)

theorem eval_weightExpr (x : Sample ℓ) (n J k : ℕ) (i : Fin ℓ) :
    (weightExpr n J k i).eval (input x) = x.1.1 i * approxPhi n J (x.1.2 i) k := by
  rw [weightExpr, Expr.eval, eval_phiExpr]
  rfl

theorem field_weightExpr (n J k : ℕ) (i : Fin ℓ) : (weightExpr n J k i).field :=
  ⟨trivial, field_phiExpr n J k trivial⟩

theorem safe_weightExpr {n : ℕ} (hn : 0 < n) (ρ : Slot ℓ → ℝ) (J k : ℕ) (i : Fin ℓ) :
    (weightExpr n J k i).safe ρ :=
  ⟨trivial, safe_phiExpr hn J k trivial⟩

theorem ops_weightExpr (n J k : ℕ) (i : Fin ℓ) :
    (weightExpr n J k i).ops ≤ 6 * kernelWork n J k + 2 := by
  rw [weightExpr, Expr.ops, Expr.ops]
  have := ops_phiExpr n J k (e := (.var (.rate i) : Expr (Slot ℓ))) le_rfl
  omega

theorem eval_massExpr (x : Sample ℓ) (n J k : ℕ) :
    (massExpr ℓ n J k).eval (input x) = approxMass n J x.1 k := by
  simp only [massExpr, eval_sumExpr, eval_weightExpr, approxMass]

theorem field_massExpr (ℓ n J k : ℕ) : (massExpr ℓ n J k).field :=
  field_sumExpr (field_weightExpr n J k)

theorem safe_massExpr {n : ℕ} (hn : 0 < n) (ρ : Slot ℓ → ℝ) (J k : ℕ) :
    (massExpr ℓ n J k).safe ρ :=
  safe_sumExpr (safe_weightExpr hn ρ J k)

theorem ops_massExpr (ℓ n J k : ℕ) :
    (massExpr ℓ n J k).ops ≤ 9 * rowWork ℓ n J k := by
  refine (ops_sumExpr (f := weightExpr n J k) (ops_weightExpr n J k)).trans ?_
  have := (work_bounds ℓ n J k).1
  unfold rowWork
  nlinarith

theorem eval_posteriorExpr (x : Sample ℓ) (n J k : ℕ) (i : Fin ℓ) :
    (posteriorExpr n J k i).eval (input x) = approxPosterior n J x.1 k i := by
  rw [posteriorExpr, Expr.eval, eval_weightExpr, eval_massExpr, approxPosterior]

theorem field_posteriorExpr (n J k : ℕ) (i : Fin ℓ) : (posteriorExpr n J k i).field :=
  ⟨field_weightExpr n J k i, field_massExpr ℓ n J k⟩

theorem safe_posteriorExpr {x : Sample ℓ} {n J : ℕ} [NeZero ℓ] (hx : Ready n J x)
    (k : ℕ) (i : Fin ℓ) : (posteriorExpr n J k i).safe (input x) := by
  refine ⟨safe_weightExpr hx.1 _ _ _ _, safe_massExpr hx.1 _ _ _, ?_⟩
  rw [eval_massExpr]
  exact hx.mass_pos k

theorem ops_posteriorExpr_row (n J k : ℕ) (i : Fin ℓ) :
    (posteriorExpr n J k i).ops ≤ 18 * rowWork ℓ n J k := by
  rw [posteriorExpr, Expr.ops]
  have := work_bounds ℓ n J k
  have := ops_weightExpr n J k i
  have := ops_massExpr ℓ n J k
  omega

theorem ops_posteriorExpr {n J k : ℕ} (hk : k ≤ n) (hJ : 0 < J) (i : Fin ℓ) :
    (posteriorExpr n J k i).ops ≤ 90*(ℓ+1)*(n+1)^(2*J) := by
  have ha : k + 1 ≤ (n+1)^J :=
    (Nat.succ_le_succ hk).trans (Nat.le_self_pow hJ.ne' _)
  have hb : n^J + 1 ≤ 2*(n+1)^J := by
    have : n^J ≤ (n+1)^J := Nat.pow_le_pow_left (Nat.le_succ n) J
    omega
  have hc : kernelWork n J k ≤ 5*(n+1)^(2*J) := by
    rw [kernelWork, Nat.mul_comm 2 J, pow_mul]
    exact (Nat.add_le_add (Nat.pow_le_pow_left hb 2) (Nat.pow_le_pow_left ha 2)).trans_eq
      (by ring)
  refine (ops_posteriorExpr_row n J k i).trans ?_
  rw [rowWork]
  exact (Nat.mul_le_mul_left 18 (Nat.mul_le_mul_left (ℓ+1) hc)).trans_eq (by ring)

/-- The normalized coordinate has the uniform error bound even in the tail,
without a lower cutoff on the true mixture mass. -/
theorem posteriorExpr_error [NeZero ℓ] {x : Sample ℓ} {δ R : ℝ} {n J : ℕ}
    (hδ : 0 < δ) (hη : InBox δ R x.1) (hn : R < (n:ℝ)) (hJ : 0 < J)
    (k : ℕ) (i : Fin ℓ) :
    |(posteriorExpr n J k i).eval (input x) - posterior x.1 k i| ≤ R^2 / (n:ℝ)^J := by
  rw [eval_posteriorExpr]
  exact approxPosterior_error hδ hη hn hJ k i

end GraphClustering.UniformExp
