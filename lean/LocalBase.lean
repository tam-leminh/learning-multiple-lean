module

public import PairVertex
public import DegreeAveragesLaw
public import PathMatrixGraph

/-! Finite patterns of present edges and specified degrees. -/
@[expose] public section
noncomputable section
open Finset
open GraphClustering.Degree

namespace GraphClustering.LocalLaw

variable {ℓ n : ℕ} {V : Type} [Fintype V] [DecidableEq V]

def rate (η : Param ℓ) (τ : ℝ) (a b : Label ℓ) : ℝ :=
  η.2 a.1 * η.2 b.1 * (if a.2 = b.2 then 1+τ else 1-τ) / mean η

def starMass (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ) (u : V → Bool) : ℝ :=
  ∑ a, labelWeight η a * ∏ i, coin (rate η τ (x i) a / n) (u i)

def starProb (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ) (d : V → ℕ) : ℝ :=
  ∑ u : Fin (n - Fintype.card V) → V → Bool, (∏ j, starMass n η τ x (u j)) *
    if ∀ i, (∑ j, if u j i then (1:ℕ) else 0) = d i then 1 else 0

def Simple (E : Finset (V × V)) : Prop := ∀ e ∈ E, e.swap ∉ E

def degreeIn (E : Finset (V × V)) (i : V) : ℕ :=
  ∑ e ∈ E, if i = e.1 ∨ i = e.2 then 1 else 0

def sortEdge (i j : Fin n) : Edge n := (min i j, max i j)

def edges (E : Finset (V × V)) (f : V ↪ Fin n) : Finset (Edge n) :=
  E.image fun e => sortEdge (f e.1) (f e.2)

def occurs (E : Finset (V × V)) (d : V → ℕ) (f : V ↪ Fin n) (g : Graph n) : Prop :=
  (∀ e ∈ edges E f, g e = true) ∧ ∀ i, degree g (f i) = degreeIn E i + d i

def limitMass (η : Param ℓ) (τ : ℝ) (E : Finset (V × V)) (d : V → ℕ)
    (x : V → Label ℓ) : ℝ :=
  (∏ i, labelWeight η (x i)) * (∏ e ∈ E, rate η τ (x e.1) (x e.2)) *
    ∏ i, phi (η.2 (x i).1) (d i)

def line (j : ℕ) : Finset (Fin (j+1) × Fin (j+1)) :=
  Finset.univ.image fun i : Fin j => (i.castSucc, i.succ)

end GraphClustering.LocalLaw
end
