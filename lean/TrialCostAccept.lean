module

public import TrialCostProbe

/-! Cost of the finite block tests, including the complete projected iteration. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

open Probe ContinuousLinearMap InnerProductSpace Real
open scoped RealInnerProductSpace

variable {X : Type} {S T : Set (X → ℝ)} {n p k a b c : ℕ}
  {u v : X → E n} {M : X → Rect n p} {H : X → Op n} {f : X → ℝ}
variable {s : X → Hist n p} {v₀ : X → E p} {i : ℕ}
open TrialSearch
variable {P Q : X → Prop} {g : X → ℝ}


def Test (S : Set (X → ℝ)) (a : ℕ) (P : X → Prop) : Prop :=
  Can S a (fun x => if P x then 1 else 0)

theorem Test.weaken (hp : Test S a P) (h : S ⊆ T) : Test T a P :=
  Can.weaken hp h

theorem Test.le (hf : Can S a f) (hg : Can S b g) :
    Test S (a+b+1) (fun x => f x ≤ g x) :=
  hf.branch hg (.const S 1) (.const S 0)

theorem Test.lt (hf : Can S a f) (hg : Can S b g) :
    Test S (b+a+1) (fun x => f x < g x) := by
  refine (hg.branch hf (.const S 0) (.const S 1)).congr (fun x => ?_)
  by_cases h : f x < g x <;> simp [h,← not_lt]

theorem Test.choose (hp : Test S a P) (hf : Can S b f) (hg : Can S c g) :
    Can S (a+c+b+1) (fun x => if P x then f x else g x) := by
  refine (Can.branch hp (.const S 0) hg hf).congr (fun x => ?_)
  by_cases h : P x <;> simp [h]

theorem Test.and (hp : Test S a P) (hq : Test S b Q) :
    Test S (a+b+1) (fun x => P x ∧ Q x) := by
  refine (hp.choose hq (.const S 0)).congr fun x => ?_
  by_cases h : P x <;> simp [h]

theorem Test.any (s : Finset ℕ) (R : ℕ → X → Prop) (hr : ∀ j ∈ s, Test S a (R j)) :
    Test S (s.card*(a+1)+1) (fun x => ∃ j ∈ s, R j x) := by
  have h := Can.sum s (fun j x => if R j x then 1 else 0) hr
  have h' := Test.lt (Can.const S 0) h
  refine Can.congr h' fun x => ?_
  have hn (j : ℕ) (_ : j ∈ s) : (0:ℝ) ≤ if R j x then 1 else 0 := by split <;> norm_num
  have he := sum_eq_zero_iff_of_nonneg hn
  simp only [lt_iff_le_and_ne, and_iff_right (sum_nonneg hn), ne_eq, eq_comm (a := (0:ℝ)), he]
  simp

def statCost (n p : ℕ) := n*(scoreCost n p+1)

theorem statistic_run (hv : Vec S 0 v₀) (hH : Mat S 0 H) (hM : Mat S 0 M)
    (J : Finset ℕ) (hJ : ∀ i ∈ J, i < n) :
    Can S (statCost n p) (fun x => statistic (H x) J (v₀ x) (M x)) := by
  have hj : J.card ≤ n := by
    rw [← card_range n]
    exact card_le_card (fun i hi => mem_range.mpr (hJ i hi))
  exact (Can.sum J _ (fun i hi => score_run hv hH hM (hJ i hi))).mono
    (Nat.mul_le_mul_right _ hj)

def anyCost (n p : ℕ) := n * (statCost n p + 1 + 1) + 1

theorem test_blocks (hv : Vec S 0 v₀) (hH : Mat S 0 H) (hM : Mat S 0 M)
    (t : Params) (r : ℝ) (ht : steps t n r ≤ n) :
    Test S (anyCost n p) (fun x => ∃ j ∈ range (steps t n r / width r),
      width r * t.b^2 * r^2 / 10 < statistic (H x) (block r j) (v₀ x) (M x)) := by
  have hj : (range (steps t n r / width r)).card ≤ n := by
    rw [card_range]
    exact (Nat.div_le_self _ _).trans ht
  refine Can.mono (Test.any _ _ (a := statCost n p+1) ?_)
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hj) 1)
  intro j h
  have hj' := (Nat.mul_le_mul_right (width r) (mem_range.mp h)).trans (Nat.div_mul_le_self _ _)
  exact Test.lt (a := 0) (b := statCost n p) (Can.const S _) (statistic_run hv hH hM (block r j)
    (fun _ hi => lt_of_lt_of_le (mem_Ico.mp hi).2 (hj'.trans ht)))

def acceptCost (n p : ℕ) := clipCost n + p*normCost p 0 (0*2+1) + anyCost n p

theorem test_accepts (hv : Vec S 0 v₀) (hH : Mat S 0 H) (hM : Mat S 0 M)
    (hs : ∀ x, Probe.Sym (H x)) (t : Params) (r : ℝ) (ht : steps t n r ≤ n) :
    Test S (acceptCost n p) (fun x => accepts t r (H x) (v₀ x) (M x)) := by
  obtain ⟨U,hu,hK⟩ := hH.clip hs r t.D
  have h0 := hv.normal (mat_cut (w := fun _ => 0) (k := 0) (fun i _ => Vec.const S 0))
  obtain ⟨V,hv,hv'⟩ := h0.store
  obtain ⟨T,ha,hut,hvt⟩ := hu.append hv hu.inputs
  exact ha.can (test_blocks (hv'.weaken hvt) (hK.weaken hut) (hM.weaken ha.inputs) t r ht)

end GraphClustering.TrialCost
end
