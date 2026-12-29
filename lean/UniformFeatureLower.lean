module

public import UniformCycleTableCost
public import UniformExecute

/-! Run each interpolation instruction in the feature recurrence by its
coefficient sweep. The previous rows are stored, so an input register
read costs one. Each destination is computed and written once. -/

@[expose] public section
namespace GraphClustering.Cycle.Compute.FeatureProgram

open GraphClustering.Uniform

variable {k : ℕ} {α : Type}

noncomputable def executeMiddle (middle : Bool → Bool → Row (k+1) (Index k))
    (u : FeatureRow k) (v : FeatureRow (k+1)) : Temp k → ℝ
  | (none,i) => v i
  | (some (a,b),i) => Expr.execute u (middle a b i)

noncomputable def Plan.execute : {k : ℕ} → Plan k → FeatureRow k × FeatureRow (k+1)
  | _, .start a b =>
    (fun z => Expr.execute Empty.elim (a z),fun z => Expr.execute Empty.elim (b z))
  | _, .stage prior middle out =>
    let t := prior.execute
    let x := executeMiddle middle t.1 t.2
    (t.2, fun z => Expr.execute x (out z))

theorem executeMiddle_eq (middle : Bool → Bool → Row (k+1) (Index k))
    (u : FeatureRow k) (v : FeatureRow (k+1)) :
    executeMiddle middle u v = intermediate middle u v := by
  funext z
  rcases z with ⟨_|⟨a,b⟩,i⟩
  · rfl
  · exact Expr.execute_eq u (middle a b i)

theorem Plan.execute_eq (p : Plan k) : p.execute = p.eval := by
  induction p with
  | start a b => simp only [Plan.execute, Plan.eval, Expr.execute_eq]
  | stage prior middle out ih =>
    simp only [Plan.execute, Plan.eval, ih, executeMiddle_eq, Expr.execute_eq]

def rowCharge (f : Row k α) :=
  ((destinations k).map fun z => Expr.charge (fun _ => 1) (f z) + 1).sum

def Plan.charge : {k : ℕ} → Plan k → ℕ
  | _, .start a b => rowCharge a + rowCharge b
  | _, .stage prior middle out => prior.charge +
    (rowCharge (middle true true) + rowCharge (middle true false) +
    rowCharge (middle false true) + rowCharge (middle false false)) + rowCharge out

private theorem expression_bound (a : Expr α) :
    Expr.charge (fun _ => 1) a ≤ a.cost := by
  have hu : Uses (fun _ => True) a := by
    induction a <;> trivial
  simpa only [one_mul] using Expr.charge_le (c := fun _ => 1) (L := 1)
    le_rfl (fun _ _ => le_rfl) hu

theorem rowCharge_le (f : Row k α) : rowCharge f ≤ rowCost f := by
  unfold rowCharge rowCost
  induction destinations k with
  | nil => exact le_rfl
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Nat.add_le_add_right (expression_bound _) 1) ih

theorem Plan.charge_le (p : Plan k) : p.charge ≤ p.cost := by
  induction p with
  | start a b => exact Nat.add_le_add (rowCharge_le a) (rowCharge_le b)
  | stage prior middle out ih =>
    exact Nat.add_le_add (Nat.add_le_add ih (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (rowCharge_le _) (rowCharge_le _))
        (rowCharge_le _)) (rowCharge_le _))) (rowCharge_le out)

end GraphClustering.Cycle.Compute.FeatureProgram
