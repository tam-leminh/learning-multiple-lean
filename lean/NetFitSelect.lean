module

public import NetFitGrid
public import NetEval
public import Mathlib.Order.PiLex

/-! Selection by least squared histogram error. The code itself breaks ties
in lexicographic order. The output is a sum over winner flags, which
avoids replicating an iterated minimum in the arithmetic expression. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree NetEval

variable {ℓ d n : ℕ} [NeZero ℓ] {δ R : ℝ}

abbrev Data (ℓ : ℕ) := ℝ × ℝ × (Fin (2*ℓ) → ℝ)
abbrev Index (ℓ d n : ℕ) [NeZero ℓ] := Code ℓ (d * (d * n))

def loss (z y : Fin (2*ℓ) → ℝ) : ℝ := ∑ k, (y k - z k)^2

def score (x : Data ℓ) (i : Index ℓ d n) : ℝ :=
  loss x.2.2 (approxFirst (d*n) 1 (point (d*n) i))

def eligible (x : Data ℓ) (i : Index ℓ d n) : Prop :=
  InBox (x.1/2) (x.2.1+1) (point (d*n) i)

def tie (i : Index ℓ d n) := toLex (toLex i.1, toLex i.2)

def key (x : Data ℓ) (i : Index ℓ d n) := toLex (score x i, tie i)

def winner (x : Data ℓ) (i : Index ℓ d n) : Prop :=
  eligible x i ∧ ∀ j : Index ℓ d n, eligible x j → key x i ≤ key x j

open scoped Classical in
def flag (x : Data ℓ) (i : Index ℓ d n) : ℝ := if winner x i then 1 else 0

def select (d n : ℕ) (x : Data ℓ) : Param ℓ :=
  (fun k => ∑ i : Index ℓ d n, flag x i * (point (d*n) i).1 k,
   fun k => ∑ i : Index ℓ d n, flag x i * (point (d*n) i).2 k)

def fit (δ R : ℝ) (n : ℕ) (z : Fin (2*ℓ) → ℝ) : Param ℓ :=
  select (scale δ R) n (δ,R,z)

theorem winner_unique {x : Data ℓ} {i j : Index ℓ d n}
    (hi : winner x i) (hj : winner x j) : i = j := by
  have he := le_antisymm (hi.2 j hj.1) (hj.2 i hi.1)
  simpa [key, tie, Prod.ext_iff] using (show tie i = tie j from
    congrArg Prod.snd (toLex.injective he))

theorem select_eq {x : Data ℓ} {i : Index ℓ d n} (hi : winner x i) :
    select d n x = point (d*n) i := by
  classical
  have h (j : Index ℓ d n) : flag x j = if j = i then 1 else 0 := by
    simp only [flag, show winner x j ↔ j = i from ⟨fun hj => winner_unique hj hi,
      fun e => e.symm ▸ hi⟩]
  ext k <;> simp [select, h]

theorem select_spec {x : Data ℓ} {i : Index ℓ d n} (hi : eligible x i) :
    ∃ j : Index ℓ d n, eligible x j ∧ select d n x = point (d*n) j ∧ score x j ≤ score x i := by
  classical
  let T := univ.filter (fun j : Index ℓ d n => eligible x j)
  have hi' : i ∈ T := mem_filter.mpr ⟨mem_univ _,hi⟩
  obtain ⟨j, hj, hmin⟩ := T.exists_min_image (key x) ⟨i,hi'⟩
  have hw : winner x j := ⟨(mem_filter.mp hj).2,
    fun k hk => hmin k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩
  refine ⟨j, hw.1, select_eq hw, ?_⟩
  exact (Prod.Lex.le_iff.mp (hmin i hi')).elim le_of_lt (fun h => h.1.le)

theorem fit_spec (hδ : 0 < δ) (hR : δ ≤ R) (hn : 0 < n)
    (z : Fin (2*ℓ) → ℝ) {η : Param ℓ} (hη : InBox δ R η) :
    let d := scale δ R
    InBox (δ/2) (R+1) (fit δ R n z) ∧
    (∃ i : Index ℓ d n, fit δ R n z = point (d*n) i) ∧
    ∃ θ : Param ℓ, InBox (δ/2) (R+1) θ ∧ dist θ η ≤ (ℓ:ℝ)/n ∧
      loss z (approxFirst (d*n) 1 (fit δ R n z)) ≤ loss z (approxFirst (d*n) 1 θ) := by
  intro d
  obtain ⟨i, hi, hdist⟩ := cover hδ hR hn hη
  obtain ⟨j, hj, he, hmin⟩ := select_spec (x := (δ,R,z)) (i := i) hi
  have he' : fit δ R n z = point (d*n) j := he
  rw [he']
  exact ⟨hj, ⟨j,rfl⟩, point (d*n) i, hi, hdist, hmin⟩

end GraphClustering.NetFit
end
