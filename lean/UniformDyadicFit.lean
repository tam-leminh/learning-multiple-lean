module

public import UniformDyadicAt
public import UniformGridProgram

/-! Composition of the checked grid generator and the exact posterior
generator. The two additional input slots contain the fixed exponential
of the inverse scale and the observed degree, respectively. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformDyadic

open NetEval
variable {d n k ℓ : ℕ} {δ R : ℝ} {η : Degree.Param ℓ}

abbrev FitSlot (ℓ : ℕ) := NetFit.Input ℓ ⊕ Bool

noncomputable def fitInput (d : ℕ) (x : NetFit.Data ℓ) (k : ℕ) : FitSlot ℓ → ℝ
  | .inl b => NetFit.read x b
  | .inr false => Real.exp (-1 / (d : ℝ))
  | .inr true => k

def embed (b : NetFit.Input ℓ) : Expr (FitSlot ℓ) := .var (.inl b)

def fitBound (d ℓ n : ℕ) :=
  NetFit.fitWork ℓ d 1 * 2 ^ (2 * (2*ℓ-1) + 3) * n ^ (2 * (2*ℓ-1) + 3)

def fittedCost (d ℓ n : ℕ) := posteriorAtCost d ℓ n * (fitBound d ℓ n * 2 + 2)

variable [NeZero ℓ]

def fittedSlot (hd : 0 < d) (n : ℕ) : DegreeSlot ℓ → Expr (FitSlot ℓ)
  | .inl .base => .var (.inr false)
  | .inl (.weight i) =>
      (UniformGrid.selectWeight hd (UniformFit.mesh_pos n) i).expr.bind embed
  | .inl (.rate i) =>
      (UniformGrid.selectRate hd (UniformFit.mesh_pos n) i).expr.bind embed
  | .inr _ => .var (.inr true)

def fitted (hd : 0 < d) (n : ℕ) (i : Fin ℓ) : Expr (FitSlot ℓ) :=
  (posteriorAt d n i).bind (fittedSlot hd n)

theorem fittedSlot_eval (hd : 0 < d) (n : ℕ) (x : NetFit.Data ℓ) (k : ℕ) :
    (fun a => (fittedSlot hd n a).eval (fitInput d x k)) =
      degreeInput d (NetFit.select d (UniformFit.mesh n) x) k := by
  funext a
  match a with
  | .inl .base => rfl
  | .inl (.weight i) =>
    rw [fittedSlot, Expr.eval_bind]
    exact (UniformGrid.selectWeight hd (UniformFit.mesh_pos n) i).value x
  | .inl (.rate i) =>
    rw [fittedSlot, Expr.eval_bind]
    exact (UniformGrid.selectRate hd (UniformFit.mesh_pos n) i).value x
  | .inr _ => rfl

theorem fittedSlot_safe (hd : 0 < d) (n : ℕ) (x : NetFit.Data ℓ) (k : ℕ) (a : DegreeSlot ℓ) :
    (fittedSlot hd n a).safe (fitInput d x k) := by
  match a with
  | .inl .base => trivial
  | .inl (.weight i) =>
    rw [fittedSlot]
    apply Expr.safe_bind
    · exact fun _ => trivial
    · exact (UniformGrid.selectWeight hd (UniformFit.mesh_pos n) i).safe x
  | .inl (.rate i) =>
    rw [fittedSlot]
    apply Expr.safe_bind
    · exact fun _ => trivial
    · exact (UniformGrid.selectRate hd (UniformFit.mesh_pos n) i).safe x
  | .inr _ => trivial

theorem fittedSlot_ops (hd : 0 < d) (hn : 0 < n) (a : DegreeSlot ℓ) :
    (fittedSlot hd n a).ops ≤ fitBound d ℓ n * 2 + 1 := by
  have hw : NetFit.coordWork ℓ d (UniformFit.mesh n) ≤ fitBound d ℓ n := by
    refine le_trans ?_ (UniformFit.fit_work_bound ℓ d hn)
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (NeZero.pos ℓ))
  have hb (t : Expr (NetFit.Input ℓ)) (ht : t.ops ≤ NetFit.coordWork ℓ d (UniformFit.mesh n)) :
      (t.bind embed).ops ≤ fitBound d ℓ n * 2 + 1 :=
    (Expr.ops_bind (N := 1) (σ := embed) (fun _ => le_rfl) t).trans
      ((Nat.mul_le_mul_right 2 (ht.trans hw)).trans (Nat.le_succ _))
  match a with
  | .inl .base => exact Nat.succ_le_succ (Nat.zero_le _)
  | .inl (.weight i) => exact hb _ (UniformGrid.selectWeight hd (UniformFit.mesh_pos n) i).work
  | .inl (.rate i) => exact hb _ (UniformGrid.selectRate hd (UniformFit.mesh_pos n) i).work
  | .inr _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem fitted_ops (hd : 0 < d) (hn : 0 < n) (i : Fin ℓ) :
    (fitted hd n i).ops ≤ fittedCost d ℓ n :=
  (Expr.ops_bind (fittedSlot_ops hd hn) _).trans
    (Nat.mul_le_mul_right _ (posteriorAt_ops d hn i))

/-- No fitted parameter or fitted grid index is supplied to this expression. -/
theorem fitted_spec (hδ : 0 < δ) (hR : δ ≤ R) (hη : Degree.InBox δ R η)
    (hn : 0 < n) (z : Fin (2*ℓ) → ℝ) (hk : k ≤ n^2) (i : Fin ℓ) :
    let d := NetFit.scale δ R
    let e := fitted (NetFit.scale_pos δ R) n i
    let v := fitInput d (δ,R,z) k
    e.eval v = Degree.posterior (UniformFit.fit δ R n z) k i ∧
      e.safe v ∧ e.ops ≤ fittedCost d ℓ n := by
  have hf := fit_posterior hδ hR hη hn z hk i
  refine ⟨?_, ?_, fitted_ops _ hn i⟩
  · rw [fitted, Expr.eval_bind, fittedSlot_eval]
    exact hf.1
  · rw [fitted]
    apply Expr.safe_bind _ (fittedSlot_safe _ _ _ _)
    rw [fittedSlot_eval]
    exact hf.2.1

end GraphClustering.UniformDyadic
