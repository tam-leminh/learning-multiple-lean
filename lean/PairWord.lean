module

public import PairMode

/-! Summing functions of independent single colours or ordered pairs. -/

@[expose] public section
noncomputable section
open Finset Fintype Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {C I J : Type} [Fintype C] [Fintype I] [Fintype J]
variable {D : Type} [Fintype D] {k l m : ℕ}


abbrev State (C : Type) := C → ℕ
abbrev Slot (m : ℕ) := Fin m × Bool

def push (a : D → ℝ) (u : D → State C) (F : State C → ℝ) (x : State C) :=
  ∑ j, a j * F (x + u j)

omit [Fintype C] in
theorem push_sum (a : D → ℝ) (u : D → State C) (F : State C → ℝ)
    (x : State C) (k : ℕ) :
    (push a u)^[k] F x =
      ∑ f : Fin k → D, (∏ i, a (f i)) * F (x + ∑ i, u (f i)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',push,← Equiv.sum_comp
      (Fin.consEquiv (n := k) (fun _ => D)),Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mul_assoc,add_assoc]

omit [Fintype C] in
theorem push_commute (a : D → ℝ) (u : D → State C) (b : I → ℝ) (v : I → State C) :
    Function.Commute (push a u) (push b v) := by
  intro F
  ext x
  simp only [push,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [add_right_comm,mul_left_comm]

abbrev step (a : C → ℝ) := push a bump

def both (j : C × C) := bump j.1 + bump j.2

abbrev link (P : C × C → ℝ) := push P both

omit [Fintype C] in
theorem sum_bump (f : I → C) : ∑ i, bump (f i) = hist f := by
  ext c
  rw [Finset.sum_apply,hist_eq]
  rfl

theorem step_sum (a : C → ℝ) (F : State C → ℝ) (x : State C) (k : ℕ) :
    (step a)^[k] F x = ∑ f : Fin k → C, (∏ i, a (f i)) * F (x + hist f) := by
  simp only [step,push_sum,sum_bump]

omit [Fintype C] in
def unzip (m : ℕ) (C : Type) : (Fin m → C × C) ≃ (Slot m → C) where
  toFun f := fun z => if z.2 then (f z.1).1 else (f z.1).2
  invFun g := fun i => (g (i,true),g (i,false))
  left_inv _ := by funext i; simp
  right_inv _ := by funext z; rcases z with ⟨i,_|_⟩ <;> rfl

omit [Fintype C] in
theorem unzip_hist (f : Fin m → C × C) :
    ∑ i, both (f i) = hist (unzip m C f) := by
  rw [← sum_bump,Fintype.sum_prod_type]
  simp [unzip,both]

def pairMass (P : C × C → ℝ) (f : Slot m → C) :=
  ∏ i, P (f (i,true),f (i,false))

theorem link_sum (P : C × C → ℝ) (F : State C → ℝ) (x : State C) (m : ℕ) :
    (link P)^[m] F x = ∑ f : Slot m → C, pairMass P f * F (x + hist f) := by
  rw [link,push_sum]
  refine Fintype.sum_equiv (unzip m C) _ _ fun f => ?_
  rw [unzip_hist]
  simp [pairMass,unzip]

def iid (a : C → ℝ) (j : C × C) := a j.1 * a j.2

theorem iid_step (a : C → ℝ) (F : State C → ℝ) (x : State C) :
    link (iid a) F x = step a (step a F) x := by
  simp only [link,step,push,Fintype.sum_prod_type,iid,both,mul_sum,mul_assoc,add_assoc]

theorem iid_mass (a : C → ℝ) (f : Slot m → C) :
    pairMass (iid a) f = ∏ c, a c ^ hist f c := by
  rw [← hist_prod f a,Fintype.prod_prod_type]
  simp [pairMass,iid]

def hit (N x : State C) : ℝ := if x = N then 1 else 0

theorem step_atom_le {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) (N x : State C)
    (k : ℕ) (h : State C) (he : x+h = N) :
    (step a)^[k] (hit N) x ≤ atom a k h := by
  rw [step_sum]
  have hx (f : Fin k → C) :
      (∏ i, a (f i)) * hit N (x+hist f) = if hist f = h then (∏ i, a (f i)) else 0 := by
    by_cases hf : hist f = h <;> simp [hit,← he,hf]
  simp only [hx]
  have ht := mass_le (Fin k) ha h
  rw [Fintype.card_fin] at ht
  convert ht using 2
  congr 1
  exact Subsingleton.elim _ _

end GraphClustering.PairCount
end
