module

public import UniformDyadic
public import NetEval
public import UniformFit

/-! A posterior coordinate with a data-dependent degree. Even outside
the support of the graph law, every Boolean adjacency array has degree
at most n². The size bound charges every unselected row as well. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval
variable {d n k ℓ : ℕ} {δ R : ℝ} {η : Degree.Param ℓ}

abbrev DegreeSlot (ℓ : ℕ) := Slot ℓ ⊕ Unit

noncomputable def degreeInput (d : ℕ) (η : Degree.Param ℓ) (k : ℕ) : DegreeSlot ℓ → ℝ :=
  Sum.elim (input d η) (fun _ => k)

def row (d n k : ℕ) (i : Fin ℓ) : Expr (DegreeSlot ℓ) :=
  (posterior d ℓ n k i).bind (fun a => .var (.inl a))

def select (d n : ℕ) (i : Fin ℓ) : ℕ → Expr (DegreeSlot ℓ)
  | 0 => .zero
  | j+1 => .branch (natExpr j) (.var (.inr ())) (row d n j i) (select d n i j)

def posteriorAt (d n : ℕ) (i : Fin ℓ) : Expr (DegreeSlot ℓ) :=
  select d n i (n^2+1)

theorem row_eval (hg : ∀ i, onGrid d n (η.2 i)) (k t : ℕ) (i : Fin ℓ) :
    (row d n k i).eval (degreeInput d η t) = Degree.posterior η k i := by
  rw [row, Expr.eval_bind]
  exact posterior_eval hg k i

theorem select_eval (hg : ∀ i, onGrid d n (η.2 i)) {m : ℕ} (hk : k < m) (i : Fin ℓ) :
    (select d n i m).eval (degreeInput d η k) = Degree.posterior η k i := by
  induction m with
  | zero => omega
  | succ j ih =>
    have ht : (Expr.var (.inr ())).eval (degreeInput d η k) = (k : ℝ) := rfl
    rw [select, Expr.eval, natExpr_eval, ht]
    simp only [Nat.cast_le]
    split
    · obtain rfl : j = k := by omega
      exact row_eval hg _ _ _
    · exact ih (by omega)

theorem posteriorAt_eval (hg : ∀ i, onGrid d n (η.2 i)) (hk : k ≤ n^2) (i : Fin ℓ) :
    (posteriorAt d n i).eval (degreeInput d η k) = Degree.posterior η k i :=
  select_eval hg (Nat.lt_succ_of_le hk) i

theorem select_safe [NeZero ℓ] (hδ : 0 < δ) (hη : Degree.InBox δ R η)
    (hg : ∀ i, onGrid d n (η.2 i)) (k m : ℕ) (i : Fin ℓ) :
    (select d n i m).safe (degreeInput d η k) := by
  induction m with
  | zero => trivial
  | succ j ih =>
    rw [select, Expr.safe, row]
    refine ⟨natExpr_safe _ _, trivial, ?_, ih⟩
    apply Expr.safe_bind
    · exact fun _ => trivial
    · exact posterior_safe hδ hη hg j i

theorem posteriorAt_safe [NeZero ℓ] (hδ : 0 < δ) (hη : Degree.InBox δ R η)
    (hg : ∀ i, onGrid d n (η.2 i)) (k : ℕ) (i : Fin ℓ) :
    (posteriorAt d n i).safe (degreeInput d η k) :=
  select_safe hδ hη hg k _ i

theorem posteriorCost_mono (d ℓ k : ℕ) {m : ℕ} (hn : n ≤ m) :
    posteriorCost d ℓ n k ≤ posteriorCost d ℓ m k := by
  unfold posteriorCost weightCost rateCost
  dsimp only [branchCost]
  gcongr

theorem row_ops (d : ℕ) (hn : 0 < n) (hk : k ≤ n^2) (i : Fin ℓ) :
    (row d n k i).ops ≤ coefficient d ℓ * n^6 * 2 := by
  have h := (posterior_ops d n k i).trans
    ((posteriorCost_mono d ℓ k (show n ≤ n^2 from Nat.le_self_pow (by decide) _)).trans
      (posteriorCost_le d ℓ (by positivity : 0 < n^2) hk))
  rw [← pow_mul] at h
  rw [row]
  exact (Expr.ops_bind (N := 1) (fun _ => le_rfl) _).trans (Nat.mul_le_mul_right 2 h)

def stepCost (d ℓ n : ℕ) := 2*n^2+1+1 + coefficient d ℓ * n^6 * 2 + 1

theorem select_ops (d : ℕ) (hn : 0 < n) (i : Fin ℓ) {m : ℕ} (hm : m ≤ n^2+1) :
    (select d n i m).ops ≤ m * stepCost d ℓ n + 1 := by
  induction m with
  | zero => simp [select, Expr.ops]
  | succ j ih =>
    rw [select, Expr.ops, natExpr_ops, Expr.ops, Nat.succ_mul j (stepCost d ℓ n)]
    have := row_ops d hn (show j ≤ n^2 by omega) i
    have := ih (by omega)
    unfold stepCost at *
    omega

def posteriorAtCost (d ℓ n : ℕ) := (n^2+1) * stepCost d ℓ n + 1

theorem posteriorAt_ops (d : ℕ) (hn : 0 < n) (i : Fin ℓ) :
    (posteriorAt d n i).ops ≤ posteriorAtCost d ℓ n :=
  select_ops d hn i le_rfl

/-- Plug in the real outputs of the dyadic fit. Every comparison, root,
power and denominator in this coordinate is certified for every sample. -/
theorem fit_posterior [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) (hη : Degree.InBox δ R η)
    (hn : 0 < n) (z : Fin (2*ℓ) → ℝ) (hk : k ≤ n^2) (i : Fin ℓ) :
    let d := NetFit.scale δ R
    let θ := UniformFit.fit δ R n z
    let e := posteriorAt d n i
    e.eval (degreeInput d θ k) = Degree.posterior θ k i ∧
      e.safe (degreeInput d θ k) ∧ e.ops ≤ posteriorAtCost d ℓ n := by
  have hg : ∀ j, onGrid (NetFit.scale δ R) n ((UniformFit.fit δ R n z).2 j) :=
    UniformFit.fit_rates hδ hR n z hη
  exact ⟨posteriorAt_eval hg hk i,
    posteriorAt_safe (half_pos hδ) (UniformFit.fit_spec hδ hR n z hη).1 hg k i,
    posteriorAt_ops _ hn i⟩

end GraphClustering.UniformDyadic
