module

public import UniformRaw

/-! A finite table interpreter for the path calculation. Every scalar
instruction returns its value, domain condition and arithmetic charge. The
extra counter records the stores of scalar results outside the subset
recurrence, whose table writes are already included in its arithmetic cap. -/

@[expose] public section
namespace GraphClustering.UniformRaw.Cache

variable {A B : Type} {n : ℕ}

/-- A completed computation with its safety and work information. -/
structure Step (A : Type) where
  value : A
  safe : Prop
  work : ℕ
  writes : ℕ
  paid : writes ≤ work

def done (x : A) : Step A := ⟨x,True,0,0,le_rfl⟩

def next (s : Step A) (f : A → Step B) : Step B :=
  let t := f s.value
  ⟨t.value,s.safe ∧ t.safe,s.work + t.work,s.writes + t.writes,Nat.add_le_add s.paid t.paid⟩

def charge (k : ℕ) : Step Unit := ⟨(),True,k,0,Nat.zero_le _⟩

theorem next_value (s : Step A) (f : A → Step B) : (next s f).value = (f s.value).value := rfl
theorem next_safe (s : Step A) (f : A → Step B) :
    (next s f).safe ↔ s.safe ∧ (f s.value).safe := Iff.rfl
theorem next_work (s : Step A) (f : A → Step B) :
    (next s f).work = s.work + (f s.value).work := rfl

/-- Store every result in the natural index order. The dependent result
type permits palettes with a different number of colors for each order. -/
def buffer {Z : Fin n → Type} (f : (i : Fin n) → Step (Z i)) : Step ((i : Fin n) → Z i) :=
  let vals : List ((i : Fin n) × Step (Z i)) := List.ofFn fun i => ⟨i,f i⟩
  let read (i : Fin n) := vals[i.val]'(by simp [vals])
  ⟨fun i => cast (show Z (read i).1 = Z i by simp [read,vals]) (read i).2.value,
    ∀ v ∈ vals, v.2.safe,
    (vals.map fun v => v.2.work).sum, (vals.map fun v => v.2.writes).sum,
    by
      have h (xs : List ((i : Fin n) × Step (Z i))) :
          (xs.map fun v => v.2.writes).sum ≤ (xs.map fun v => v.2.work).sum := by
        induction xs with
        | nil => exact le_rfl
        | cons x xs ih => exact Nat.add_le_add x.2.paid ih
      exact h vals⟩

variable {Z : Fin n → Type}

theorem buffer_value (f : (i : Fin n) → Step (Z i)) :
    (buffer f).value = fun i => (f i).value := by
  funext i
  have get_eq (v : (j : Fin n) × Step (Z j)) (hZ : Z v.1 = Z i) (hv : v = ⟨i,f i⟩) :
      cast hZ v.2.value = (f i).value := by
    subst v
    rfl
  simp only [buffer]
  apply get_eq
  simp

theorem buffer_safe (f : (i : Fin n) → Step (Z i)) :
    (buffer f).safe ↔ ∀ i, (f i).safe := by
  simp [buffer,List.mem_ofFn]

theorem buffer_work (f : (i : Fin n) → Step (Z i)) :
    (buffer f).work = ∑ i, (f i).work := by
  simp [buffer,List.map_ofFn,List.sum_ofFn]

theorem ops_pos {I : Type} (a : NetEval.Expr I) : 1 ≤ a.ops := by
  cases a <;> simp only [NetEval.Expr.ops] <;> omega

theorem cost_pos {I : Type} (a : Uniform.Expr I) : 1 ≤ a.cost := by
  cases a <;> simp only [Uniform.Expr.cost] <;> first | omega | exact Nat.one_le_pow _ _ (by omega)

noncomputable def scalar {I : Type} (x : I → ℝ) (a : NetEval.Expr I) : Step ℝ :=
  ⟨a.eval x,a.safe x,a.ops,1,ops_pos a⟩

noncomputable def binary {I : Type} (x : I → ℝ) (a : Uniform.Expr I) : Step ℝ :=
  ⟨a.eval x,a.safe x,a.cost,1,cost_pos a⟩

theorem paid (s : Step A) : s.work + s.writes ≤ 2*s.work := by
  have := s.paid
  omega

end GraphClustering.UniformRaw.Cache
