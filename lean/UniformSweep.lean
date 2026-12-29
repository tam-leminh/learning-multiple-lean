module

public import NetWorkScales

/-! Canonical order through filtering, thinning and successive halvings. -/

@[expose] public section
noncomputable section
namespace GraphClustering.CandidateNet.Work
open GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Classical

variable {ℓ n : ℕ} {δ R τ₀ τ B r : ℝ} {g : Given} {x : Args ℓ}

def thinOrdered (r : ℝ) : List (Packet ℓ) → List (Packet ℓ)
  | [] => []
  | u :: us =>
    let ys := thinOrdered r us
    if ∀ v ∈ ys, r < dist u.1 v.1 then u :: ys else ys

theorem select_ordered {s : Expr (CompareSlot ℓ)} (hs : Separates s) (hr : 0 ≤ r)
    (xs : List (Packet ℓ)) : select s r xs = thinOrdered r xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [select,thinOrdered,ih,scan_true hs hr]

def canonical (n : ℕ) (τ₀ τ B : ℝ) (g : Given) (x : Args ℓ) :=
  thinOrdered (x.D*x.s) ((keptAt (mesh ℓ n) τ₀ τ B g x).map (pack x))

def canonicalSweep (n : ℕ) (τ₀ τ B : ℝ) (g : Given) :
    ℕ → Args ℓ → List (List (Packet ℓ))
  | 0, _ => []
  | k+1, y => canonical n τ₀ τ B g y.halve :: canonicalSweep n τ₀ τ B g k y.halve

theorem Implements.canonical_sweep {c : Machine ℓ}
    (h : Implements c δ R τ₀ τ B g (mesh ℓ n)) (hx : Domain δ R x) (k : ℕ) :
    c.sweep k x = canonicalSweep n τ₀ τ B g k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Machine.sweep,canonicalSweep,ih hx.halve,Machine.run,(h.radius _ hx.halve).2,
      h.kept_eq hx.halve, select_ordered h.sep hx.halve.radius]
    rfl

end GraphClustering.CandidateNet.Work
end
