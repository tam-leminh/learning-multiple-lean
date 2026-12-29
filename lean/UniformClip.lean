module

public import UniformClipIter
public import UniformVec

/-! The clipping map by a dimension-only sequence of rank-one updates.
The only real inputs are the matrix entries and the two scalars r and D.
Both guarded inverses agree with total real inversion. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformClip
open Probe NetEval UniformVec

variable {n : ℕ} {H : Op n} {ρ : Reg n → ℝ}

def fromInput (n : ℕ) : Code n :=
  fun i j => .var (.given i j)

def fromStore (n : ℕ) : Code n :=
  fun i j => .var (.stored i j)

def columnCode (k : Fin n) : V (Reg n) n :=
  smul (quot (.var .r) (.mul (.var .D) (.var .D)))
    (fun i => mul (fromInput n) (fromInput n) i k)

def step (k : Fin n) : Code n := fun i j =>
  let w := columnCode k
  let y := applyMat (fromStore n) w
  let v := fun l => fromStore n l j
  let a := inv (.add .one (inner w y))
  sub v (smul a (smul (inner w v) y)) i

def schedule (n : ℕ) : Schedule n where
  start := oneMat (Reg n) n
  step := step
  finish := mul (fromInput n) (fromStore n)

/-- A list of expression matrices generated without inspecting any real input. -/
def program (n : ℕ) : Program n := (schedule n).assemble

def columnCost (n : ℕ) := 1 + invCost (1+1+1) + 1 + dot n 1 1 + 1

def stepCost (n : ℕ) :=
  let w := columnCost n
  let y := dot n w 1
  1 + (invCost (1 + dot n w y + 1) + (dot n w 1 + y + 1) + 1) + 1

theorem fromInput_ok (H : Op n) (r D : ℝ) (B : Data n) :
    Mat (regs (entries H) r D B) (fromInput n) 1 H :=
  fun i j => S.var (regs (entries H) r D B) (.given i j)

theorem fromStore_ok (H : Data n) (r D : ℝ) (B : Op n) :
    Mat (regs H r D (entries B)) (fromStore n) 1 B :=
  fun i j => S.var (regs H r D (entries B)) (.stored i j)

theorem column_ok (H : Op n) (r D : ℝ) (B : Data n) (k : Fin n) :
    Vec (regs (entries H) r D B) (columnCode k) (columnCost n) (TrialCost.cols r D H k) := by
  let x := regs (entries H) r D B
  have h := fromInput_ok H r D B
  have hr := S.var x .r
  have hd := S.var x .D
  rw [TrialCost.cols,pow_two,pow_two]
  have hv : Vec x (fun i => mul (fromInput n) (fromInput n) i k) (dot n 1 1)
      ((H*H) (TrialCost.e k)) := fun i => h.mul h i k
  exact Vec.smul (hr.div (hd.mul hd)) hv

theorem step_ok (H : Op n) (r D : ℝ) (B : Op n) (k : Fin n) :
    Mat (regs (entries H) r D (entries B)) (step k) (stepCost n)
      (TrialCost.update B (TrialCost.cols r D H k)) := by
  let x := regs (entries H) r D (entries B)
  have hB := fromStore_ok (entries H) r D B
  have hw := column_ok H r D (entries B) k
  have hy := hB.apply hw
  have ha := ((S.one x).add (hw.inner hy)).inv
  intro i j
  have hv : Vec x (fun l => fromStore n l j) 1 (B (TrialCost.e j)) := fun l => hB l j
  rw [TrialCost.update_apply]
  exact hv.sub (Vec.smul ha (Vec.smul (hw.inner hv) hy)) i

theorem finish_ok (H : Op n) (r D : ℝ) (B : Op n) :
    Mat (regs (entries H) r D (entries B)) (schedule n).finish (dot n 1 1) (H*B) :=
  (fromInput_ok H r D (entries B)).mul (fromStore_ok (entries H) r D B)

theorem implements {m : Code n} {b : ℕ} (h : Mat ρ m b H) :
    Schedule.Implements m ρ H :=
  ⟨fun i j => (h i j).safe,funext fun i => funext fun j => (h i j).value⟩

theorem correct (H : Op n) (r D : ℝ) : (schedule n).Correct H r D where
  start := implements (oneMat_ok _ n)
  step k B := implements (step_ok H r D B k)
  finish B := implements (finish_ok H r D B)

theorem safe {H : Op n} (r D : ℝ) :
    (program n).safe (fun i j => H (TrialCost.e j) i) r D :=
  (correct H r D).result.1

theorem eval_eq (hs : Probe.Sym H) (r D : ℝ) :
    (program n).eval (fun i j => H (TrialCost.e j) i) r D =
      fun i j => Probe.clip r D H (TrialCost.e j) i :=
  (correct H r D).eval_eq hs

theorem work_bound_exact (n : ℕ) :
    (program n).work ≤ n*n + (n+2)*(n*(n*(1 + stepCost n + dot n 1 1 + 1))) := by
  have h (m : Code n) {a : ℕ} {T : Op n} {x : Reg n → ℝ} (hm : Mat x m a T)
      (ha : a ≤ 1 + stepCost n + dot n 1 1) :
      charge m ≤ n*(n*(1 + stepCost n + dot n 1 1 + 1)) :=
    charge_bound fun i j => (hm i j).ops.trans ha
  refine Schedule.assemble_bound (s := schedule n) ?_ (fun i => ?_) ?_
  · exact h _ (oneMat_ok (fun _ => 0) n) (by omega)
  · exact h _ (step_ok 0 0 0 0 i) (by omega)
  · exact h _ (finish_ok (0 : Op n) 0 0 0) (by omega)

theorem work_le_six (n : ℕ) : (program n).work ≤ 80*(n+1)^6 := by
  refine (work_bound_exact n).trans ?_
  unfold stepCost columnCost invCost dot
  dsimp only
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3),Nat.zero_le (n^4),
    Nat.zero_le (n^5),Nat.zero_le (n^6)]

theorem entries_operator (A : GraphClustering.Path.Mat n) :
    entries (Replicate.operator A) = fun i j => A i j := by
  funext i j
  rw [entries,← TrialCost.entry_coord,Replicate.entries_operator]

theorem safe_data (A : Data n) (r D : ℝ) : (program n).safe A r D := by
  have he : entries (Replicate.operator (Matrix.of A)) = A :=
    entries_operator (Matrix.of A)
  rw [← he]
  exact safe r D

theorem eval_matrix {A : GraphClustering.Path.Mat n} (h : A.IsSymm) (r D : ℝ) :
    (program n).eval (fun i j => A i j) r D =
      entries (Probe.clip r D (Replicate.operator A)) := by
  rw [← entries_operator A]
  exact eval_eq (Replicate.symm_operator h) r D

end GraphClustering.UniformClip
