module

public import PathColorCircuitResult
public import UniformDyadicBase
public import UniformOrder

/-! Color-coding by a finite sequence of table fills. The first fill uses the
given color indicators. A subsequent layer performs a weighted sum over
vertices, then a palette update. The denominator from the probability of
a colorful path is generated using the path length alone. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformPathDP

open NetEval GraphClustering.Path GraphClustering.Path.Color
open GraphClustering.Uniform (Ordered)
open UniformDyadic (natExpr fac power sumExpr)

variable {n j L R : ℕ} {I A B : Type}

abbrev Pair (n : ℕ) := Fin n × Fin n
abbrev Marker (n j : ℕ) := Fin n × Fin (j+1)
abbrev Indicators (n L R : ℕ) := (k : Fin L) → Fin R → Fin n → Fin (k.val+2) → ℝ
abbrev MeanIndex (n L R : ℕ) := Option ((Fin L × Fin R) × Pair n)

/-- A palette is ordered by its finite string of membership bits. -/
local instance paletteOrder (j : ℕ) : Ordered (Palette j) :=
  let _ := Ordered.order (I := Fin (j+1) → Bool)
  ⟨LinearOrder.lift' (fun s : Palette j => fun i => decide (i ∈ s)) (by
    intro s t h
    ext i
    simpa using congrFun h i)⟩

def states (n j : ℕ) := Ordered.items (State n j)

theorem states_mem (i : State n j) : i ∈ states n j := Ordered.mem i

theorem states_length (n j : ℕ) : (states n j).length = 2^(j+1)*n^2 :=
  (Ordered.length _).trans (card_state _ _)

/-- Each right hand side is evaluated once before the next table reads
the resulting entries. The list order is fixed by the generator. -/
structure Fill (I A : Type) where
  addresses : List I
  code : I → Expr A

def fetch [DecidableEq I] (fallback : B) (i : I) : List (I × B) → B
  | [] => fallback
  | (j,v) :: xs => if i = j then v else fetch fallback i xs

def cache [DecidableEq I] (fallback : B) (items : List I) (f : I → B) : I → B :=
  let vals := items.map fun i => (i,f i)
  fun i => fetch fallback i vals

noncomputable def Fill.run [DecidableEq I] (p : Fill I A) (x : A → ℝ) : I → ℝ :=
  cache 0 p.addresses fun i => (p.code i).eval x

def Fill.Safe (p : Fill I A) (x : A → ℝ) := ∀ i ∈ p.addresses, (p.code i).safe x

def Fill.work (p : Fill I A) := (p.addresses.map fun i => (p.code i).ops + 1).sum

structure Draw (n j : ℕ) where
  init : Fill (State n j) (Marker n j)
  move : Fill (State n j) (Pair n ⊕ State n j)
  update : Fill (State n j) (Marker n j ⊕ State n j)
  finish : Fill (Pair n) (State n j)

def initial (a : State n j) : Expr (Marker n j) :=
  sumExpr (j+1) fun b =>
    .mul (.var (a.2.1,b)) (if b ∈ a.1 then .zero else if a.2.1 = a.2.2 then .one else .zero)

def moveCode (a : State n j) : Expr (Pair n ⊕ State n j) :=
  sumExpr n fun u => .mul (.var (.inl (a.2.1,u))) (.var (.inr (a.1,u,a.2.2)))

def updateCode (a : State n j) : Expr (Marker n j ⊕ State n j) :=
  sumExpr (j+1) fun b =>
    .mul (.var (.inl (a.2.1,b))) (if b ∈ a.1 then .zero else .var (.inr (insert b a.1,a.2)))

def rhoCode (j : ℕ) : Expr A := .div (fac (j+1)) (power (natExpr (j+1)) (j+1))

def finishCode (j : ℕ) (a : Pair n) : Expr (State n j) :=
  .div (.var (∅,a)) (rhoCode j)

def draw (n j : ℕ) : Draw n j :=
  ⟨⟨states n j,initial⟩,⟨states n j,moveCode⟩,⟨states n j,updateCode⟩,
   ⟨Ordered.items _,finishCode j⟩⟩

namespace Draw

variable (D : Draw n j) (W : Mat n) (h : Fin n → Fin (j+1) → ℝ)

noncomputable def layer : ℕ → State n j → ℝ
  | 0 => D.init.run (Function.uncurry h)
  | k+1 =>
    let shifted := D.move.run (Sum.elim (Function.uncurry W) (layer k))
    D.update.run (Sum.elim (Function.uncurry h) shifted)

noncomputable def run : Pair n → ℝ := D.finish.run (D.layer W h j)

def Safe : Prop :=
  D.init.Safe (Function.uncurry h) ∧
  (∀ k < j, D.move.Safe (Sum.elim (Function.uncurry W) (D.layer W h k)) ∧
     D.update.Safe (Sum.elim (Function.uncurry h)
       (D.move.run (Sum.elim (Function.uncurry W) (D.layer W h k))))) ∧
  D.finish.Safe (D.layer W h j)

def work := D.init.work + j * (D.move.work + D.update.work) + D.finish.work

end Draw

structure Program (n L R : ℕ) where
  stage : (k : Fin L) → Draw n (k.val+1)
  combine : Fill (Pair n) (MeanIndex n L R)

def meanCode (R : ℕ) (k : Fin L) (a : Pair n) : Expr (MeanIndex n L R) :=
  if R = 0 then .zero
  else .div (sumExpr R fun r => .var (some ((k,r),a))) (natExpr R)

def combineCode (L R : ℕ) (a : Pair n) : Expr (MeanIndex n L R) :=
  sumExpr L fun k => .mul (power (.var none) (k.val+1)) (meanCode R k a)

def generate (n L R : ℕ) : Program n L R :=
  ⟨fun k => draw n (k.val+1),⟨Ordered.items _,combineCode L R⟩⟩

namespace Program

variable (P : Program n L R) (W : Mat n) (H : Indicators n L R) (t : ℝ)

noncomputable def results : Fin L × Fin R → Pair n → ℝ :=
  cache (fun _ => 0) (Ordered.items _) fun i => (P.stage i.1).run W (H i.1 i.2)

/-- Store all endpoint matrices before taking powers and averaging across draws. -/
noncomputable def feed : MeanIndex n L R → ℝ :=
  let matrices := P.results W H
  fun index => match index with
    | none => t
    | some (i,a) => matrices i a

noncomputable def run : Mat n :=
  let out := P.combine.run (P.feed W H t)
  Matrix.of fun v w => out (v,w)

def Safe : Prop :=
  (∀ k i, (P.stage k).Safe W (H k i)) ∧ P.combine.Safe (P.feed W H t)

def work := R * (∑ k, (P.stage k).work) + P.combine.work

end Program

end GraphClustering.UniformPathDP
