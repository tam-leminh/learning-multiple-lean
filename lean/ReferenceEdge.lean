module

public import PressureBound
public import PathMatrixGraph

/-! Simple graphs and ordered, oriented edges in the configuration model. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}


abbrev Present (g : Graph n) := {e : Edge n // g e = true}
abbrev Code (g : Graph n) (m : ℕ) := (Fin m ≃ Present g) × (Fin m → Bool)
abbrev Word (n m : ℕ) := Slot m → Fin n

def count (g : Graph n) := Fintype.card (Present g)

def vertex (e : Edge n) (s : Bool) := if s then e.1 else e.2

def word (c : Code g m) (p : Slot m) :=
  vertex (c.1 p.1).1 (p.2 == c.2 p.1)

def Shows (w : Word n m) (g : Graph n) := Path.Upper g ∧ ∃ c : Code g m, word c = w

theorem upper_edge (hg : Path.Upper g) (e : Present g) : e.1.1 < e.1.2 :=
  hg e.1.1 e.1.2 e.2

theorem degree_sum_edges {A : Type} [AddCommMonoid A] (hg : Path.Upper g) (f : Fin n → A) :
    ∑ i, degree g i • f i = ∑ e : Present g, (f e.1.1 + f e.1.2) := by
  have hu : ∀ e : Edge n, e ∈ univ.filter (fun e => g e = true) ↔ g e = true := by simp
  rw [← sum_subtype _ hu (fun e => f e.1 + f e.2),sum_filter]
  simp only [degree,sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : g e = true
  · have hh := (hg _ _ he).ne
    rw [ite_eq_left he,← Fintype.sum_ite_eq e.1 f,← Fintype.sum_ite_eq e.2 f,
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h₁ : e.1 = i <;> by_cases h₂ : e.2 = i <;> simp_all
  · simp [he]

theorem degree_order (hg : Path.Upper g) : 2*count g = size (degree g) := by
  have h := degree_sum_edges hg (fun _ => (1:ℕ))
  simp only [smul_eq_mul,mul_one,show (1:ℕ)+1 = 2 by decide,sum_const,card_univ] at h
  exact (mul_comm _ _).trans h.symm

theorem degree_prod (hg : Path.Upper g) (f : Fin n → ℝ) :
    ∏ i, f i ^ degree g i = ∏ e : Present g, (f e.1.1 * f e.1.2) := by
  have h := degree_sum_edges hg (fun i => Additive.ofMul (f i))
  exact congrArg Additive.toMul h

theorem hist_word (hg : Path.Upper g) (c : Code g m) :
    hist (word c) = degree g := by
  ext i
  let f := fun j : Fin n => if i = j then (1:ℕ) else 0
  have hu := hist_add (word c) f
  have hd := degree_sum_edges hg f
  have he : ∑ p, f (word c p) = ∑ e : Present g, (f e.1.1 + f e.1.2) := by
    rw [Fintype.sum_prod_type,← c.1.sum_comp]
    refine sum_congr rfl fun j _ => ?_
    cases h : c.2 j <;> simp [word,vertex,h,add_comm]
  rw [he,← hd] at hu
  simpa [f] using hu.symm

end GraphClustering.Reference
end
