module
public import NetEval
public import NetEvalWeights

/-! Uniform constructors for the arithmetic approximation used in Appendix N.
The generated expressions contain only the supplied rate expression, zero,
one, and field operations. Repeated occurrences are charged separately. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformExp

open NetEval

variable {α : Type*}

/-- Construct each positive integer from repeated addition of one. -/
def natExpr : ℕ → Expr α
  | 0 => .zero
  | k+1 => .add (natExpr k) .one

def powExpr (e : Expr α) : ℕ → Expr α
  | 0 => .one
  | k+1 => .mul (powExpr e k) e

def factExpr : ℕ → Expr α
  | 0 => .one
  | k+1 => .mul (natExpr (k+1)) (factExpr k)

/-- Direct expansion of the integer power in the exponential replacement. -/
def expExpr (n J : ℕ) (e : Expr α) : Expr α :=
  powExpr (.sub .one (.div e (natExpr (n^J)))) (n^J)

/-- The approximate Poisson mass of the requested degree. -/
def phiExpr (n J k : ℕ) (e : Expr α) : Expr α :=
  .div (.mul (expExpr n J e) (powExpr e k)) (factExpr k)

theorem eval_natExpr (ρ : α → ℝ) (k : ℕ) : (natExpr k).eval ρ = k := by
  induction k <;> simp_all [natExpr, Expr.eval]

theorem field_natExpr (k : ℕ) : (natExpr k : Expr α).field := by
  induction k <;> simp_all [natExpr, Expr.field]

theorem safe_natExpr (ρ : α → ℝ) (k : ℕ) : (natExpr k).safe ρ := by
  induction k <;> simp_all [natExpr, Expr.safe]

theorem ops_natExpr (k : ℕ) : (natExpr k : Expr α).ops = 2*k+1 := by
  induction k <;> simp_all [natExpr, Expr.ops, Nat.mul_add, Nat.add_assoc]

theorem eval_powExpr (ρ : α → ℝ) (e : Expr α) (k : ℕ) :
    (powExpr e k).eval ρ = e.eval ρ ^ k := by
  induction k <;> simp_all [powExpr, Expr.eval, pow_succ]

theorem field_powExpr {e : Expr α} (he : e.field) (k : ℕ) : (powExpr e k).field := by
  induction k <;> simp_all [powExpr, Expr.field]

theorem safe_powExpr {ρ : α → ℝ} {e : Expr α} (he : e.safe ρ) (k : ℕ) :
    (powExpr e k).safe ρ := by
  induction k <;> simp_all [powExpr, Expr.safe]

theorem ops_powExpr (e : Expr α) (k : ℕ) : (powExpr e k).ops = k*(e.ops+1)+1 := by
  induction k with
  | zero => simp [powExpr, Expr.ops]
  | succ k ih =>
    rw [powExpr, Expr.ops, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem eval_factExpr (ρ : α → ℝ) (k : ℕ) :
    (factExpr k).eval ρ = k.factorial := by
  induction k <;> simp_all [factExpr, Expr.eval, eval_natExpr, Nat.factorial_succ]

theorem field_factExpr (k : ℕ) : (factExpr k : Expr α).field := by
  induction k <;> simp_all [factExpr, Expr.field, field_natExpr]

theorem safe_factExpr (ρ : α → ℝ) (k : ℕ) : (factExpr k).safe ρ := by
  induction k <;> simp_all [factExpr, Expr.safe, safe_natExpr]

theorem ops_factExpr (k : ℕ) : (factExpr k : Expr α).ops ≤ k*(2*k+2)+1 := by
  induction k with
  | zero => simp [factExpr, Expr.ops]
  | succ k ih =>
    rw [factExpr, Expr.ops, ops_natExpr]
    nlinarith

theorem eval_expExpr (ρ : α → ℝ) (n J : ℕ) (e : Expr α) :
    (expExpr n J e).eval ρ = expApprox n J (e.eval ρ) := by
  rw [expExpr, eval_powExpr, Expr.eval, Expr.eval, Expr.eval, eval_natExpr, expApprox]

theorem field_expExpr (n J : ℕ) {e : Expr α} (he : e.field) : (expExpr n J e).field :=
  by
    unfold expExpr
    apply field_powExpr
    exact ⟨trivial, he, field_natExpr _⟩

theorem safe_expExpr {ρ : α → ℝ} {n : ℕ} (hn : 0 < n) (J : ℕ) {e : Expr α}
    (he : e.safe ρ) : (expExpr n J e).safe ρ := by
  unfold expExpr
  apply safe_powExpr
  refine ⟨trivial, he, safe_natExpr _ _, ?_⟩
  rw [eval_natExpr]
  positivity

theorem ops_expExpr (n J : ℕ) {e : Expr α} (he : e.ops ≤ 1) :
    (expExpr n J e).ops ≤ 6*(n^J+1)^2 := by
  rw [expExpr, ops_powExpr, Expr.ops, Expr.ops, Expr.ops, ops_natExpr]
  generalize n^J = d
  nlinarith

theorem eval_phiExpr (ρ : α → ℝ) (n J k : ℕ) (e : Expr α) :
    (phiExpr n J k e).eval ρ = approxPhi n J (e.eval ρ) k := by
  rw [phiExpr, Expr.eval, Expr.eval, eval_expExpr, eval_powExpr, eval_factExpr, approxPhi]

theorem field_phiExpr (n J k : ℕ) {e : Expr α} (he : e.field) : (phiExpr n J k e).field :=
  ⟨⟨field_expExpr n J he, field_powExpr he k⟩, field_factExpr k⟩

theorem safe_phiExpr {ρ : α → ℝ} {n : ℕ} (hn : 0 < n) (J k : ℕ) {e : Expr α}
    (he : e.safe ρ) : (phiExpr n J k e).safe ρ := by
  refine ⟨⟨safe_expExpr hn J he, safe_powExpr he k⟩, safe_factExpr ρ k, ?_⟩
  rw [eval_factExpr]
  positivity

theorem ops_phiExpr (n J k : ℕ) {e : Expr α} (he : e.ops ≤ 1) :
    (phiExpr n J k e).ops ≤ 6 * kernelWork n J k := by
  rw [phiExpr, Expr.ops, Expr.ops, ops_powExpr, kernelWork]
  have hu := ops_expExpr n J he
  have hf := ops_factExpr (α := α) k
  nlinarith

/-- Absolute accuracy holds over the entire closed interval, including rate zero. -/
theorem expExpr_error {n J : ℕ} {R : ℝ} {ρ : α → ℝ} {e : Expr α}
    (hn : R < (n:ℝ)) (hJ : 0 < J) (hx : 0 ≤ e.eval ρ) (hu : e.eval ρ ≤ R) :
    |(expExpr n J e).eval ρ - Real.exp (-(e.eval ρ))| ≤ R^2 / (n:ℝ)^J := by
  rw [eval_expExpr]
  rcases hx.eq_or_lt with h|h
  · simp only [← h, expApprox, zero_div, sub_zero, one_pow, neg_zero,
      Real.exp_zero, sub_self, abs_zero]
    positivity
  refine (expApprox_bounds hn hJ h hu).2.abs_sub.trans ?_
  exact mul_le_of_le_one_right (err_nonneg _ _ _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))

end GraphClustering.UniformExp
