module

public import UniformDesignLists
public import GraphRule

/-! Complete an asymptotic arithmetic procedure at every pair of dimensions.
The preliminary test is itself an arithmetic program. Below the fixed
cutoff the rule returns zero and its seed law is a point mass. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformTotal

open NetEval UniformDyadic UniformDesign
variable {n N p A d : ℕ} {α : Type}

def test (N n : ℕ) : Expr Unit :=
  .branch (natExpr N) (natExpr n) .one .zero

theorem test_eval (N n : ℕ) :
    (test N n).eval 0 = if N ≤ n then 1 else 0 := by
  simp only [test,Expr.eval,natExpr_eval,Nat.cast_le]

theorem test_safe (N n : ℕ) : (test N n).safe 0 :=
  ⟨natExpr_safe _ _,natExpr_safe _ _,trivial,trivial⟩

theorem test_work (N n : ℕ) : (test N n).ops ≤ 2*N+2*n+6 := by
  simp only [test,Expr.ops,natExpr_ops]
  omega

/-- Each branch charges for the comparison. The fallback also pays
for writing the dummy output and the no-selection flag. -/
def branch (N n : ℕ) (z : α) (q : N ≤ n → Result α) : Result α :=
  let x := if h : N ≤ n then q h else ⟨z,True,2⟩
  ⟨x.value, (test N n).safe 0 ∧ (test N n).eval 0 = (if N ≤ n then 1 else 0) ∧ x.safe,
    (test N n).ops + 1 + x.work⟩

theorem preliminary (N n p d : ℕ) :
    (test N n).ops + 1 + 2 ≤ (2*N+11)*(n+p+1)^(d+1) := by
  have h := Nat.le_self_pow (Nat.succ_ne_zero d) (n+p+1)
  refine le_trans ?_ (Nat.mul_le_mul_left (2*N+11) h)
  have ht := test_work N n
  nlinarith

theorem bound (N n p d : ℕ) (z : α) (q : N ≤ n → Result α) (x : α)
    (h : ∀ e, (q e).safe ∧ (q e).value = x ∧ (q e).work ≤ A*(n+p+1)^d) :
    let r := branch N n z q
    r.safe ∧ r.value = (if N ≤ n then x else z) ∧
    r.work ≤ (2*N+11+A)*(n+p+1)^(d+1) := by
  have hp := preliminary N n p d
  dsimp only [branch]
  rw [add_mul (2*N+11)]
  by_cases he : N ≤ n
  · rw [dite_eq_left he]
    have hw := (h he).2.2.trans (Nat.mul_le_mul_left A
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ d)))
    exact ⟨⟨test_safe N n,test_eval N n,(h he).1⟩,
      (h he).2.1.trans (ite_eq_left he).symm,Nat.add_le_add (le_trans (Nat.le_add_right _ _) hp) hw⟩
  rw [dite_eq_right he]
  exact ⟨⟨test_safe N n,test_eval N n,trivial⟩,(ite_eq_right he).symm,
    hp.trans (Nat.le_add_right _ _)⟩

noncomputable section

open Inference MeasureTheory ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {m ℓ : ℕ}

def extend (N n : ℕ) (e : Estimator Ω) (z : e.seed) : Estimator Ω where
  seed := e.seed
  random := if N ≤ n then e.random else Kernel.const _ (Measure.dirac z)
  markov := by split <;> infer_instance
  output w := if N ≤ n then e.output w else 0
  measurable := by
    by_cases h : N ≤ n
    · simpa only [ite_eq_left h] using e.measurable
    · simp only [ite_eq_right h]
      exact measurable_const

theorem extend_eq (e : Estimator Ω) (z : e.seed) (hn : N ≤ n) : extend N n e z = e := by
  unfold extend
  simp only [ite_eq_left hn]

theorem no_draw (e : Estimator Ω) (z : e.seed) (hn : n < N) :
    (extend N n e z).random = Kernel.const _ (Measure.dirac z) ∧
    ∀ w, (extend N n e z).output w = 0 := by
  exact ⟨ite_eq_right (not_le.mpr hn),fun _ => ite_eq_right (not_le.mpr hn)⟩

def rule (N : ℕ) (f : GraphSample.Rule m) (z : ∀ a n p, (f a n p).seed) : GraphSample.Rule m :=
  fun a n p => extend N n (f a n p) (z a n p)

theorem risk_eq (F : Classes ℓ) (g : Cube.Given) (f : GraphSample.Rule m)
    (z : ∀ a n p, (f a n p).seed) (hn : N ≤ n) (b l t : ℝ) :
    GraphSample.risk F g (rule N f z) b n l t = GraphSample.risk F g f b n l t := by
  unfold GraphSample.risk
  exact iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => iSup_congr fun _ => by
    rw [rule,extend_eq _ _ hn]

end
end GraphClustering.UniformTotal
