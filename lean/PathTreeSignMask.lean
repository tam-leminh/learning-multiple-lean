module

public import PathTreeSignDefs

/-! For a signed product law and a test depending only on marked
coordinates, first sum all unmarked coordinates without absolute values. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree

variable {I : Type} [Fintype I] [DecidableEq I]

def mask (M : Finset I) (a : I → Bool) (i : I) := if i ∈ M then a i else false

def cost (M : Finset I) (w : I → Bool → ℝ) (i : I) :=
  if i ∈ M then ∑ a, |w i a| else |∑ a, w i a|

theorem mask_bound (M : Finset I) (w : I → Bool → ℝ) (T : (I → Bool) → ℝ)
    {B : ℝ} (hT : ∀ a, |T a| ≤ B) (hm : ∀ a, T (mask M a) = T a) :
    |∑ a : I → Bool, (∏ i, w i (a i)) * T a| ≤ B * ∏ i, cost M w i := by
  let g (i : I) (c a : Bool) :=
    w i a * (if (if i ∈ M then a else false) = c then 1 else 0)
  let G (i : I) (c : Bool) := ∑ a, g i c a
  have he (a b : I → Bool) : (∏ i, g i (b i) (a i)) =
      if mask M a = b then ∏ i, w i (a i) else 0 := by
    simp only [g, prod_mul_distrib, Fintype.prod_ite_zero, prod_const_one]
    have hm : (∀ i, (if i ∈ M then a i else false) = b i) ↔ mask M a = b := funext_iff.symm
    simp only [hm,mul_ite,mul_one,mul_zero]
  have hc (i : I) : ∑ c, |G i c| = cost M w i := by
    by_cases hi : i ∈ M <;> simp [cost,G,g,hi,add_comm]
  have hsum : (∑ a : I → Bool, (∏ i, w i (a i)) * T a) =
      ∑ b : I → Bool, T b * ∏ i, G i (b i) := by
    have h (b : I → Bool) : (∏ i, G i (b i)) = ∑ a : I → Bool,
        if mask M a = b then ∏ i, w i (a i) else 0 := by
      rw [show (∏ i, G i (b i)) = ∑ a : I → Bool, ∏ i, g i (b i) (a i) from
        Fintype.prod_sum (κ := fun _ => Bool) (fun i => g i (b i))]
      simp only [he]
    simp only [h,mul_sum]
    rw [sum_comm (s := (univ : Finset (I → Bool))) (f := fun b a =>
      T b * (if mask M a = b then ∏ i, w i (a i) else 0))]
    simp [hm,mul_comm]
  rw [hsum]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [← hc, Fintype.prod_sum (κ := fun _ => Bool) (fun i c => |G i c|), mul_sum]
  exact sum_le_sum fun b _ => by
    rw [abs_mul,Finset.abs_prod]
    exact mul_le_mul_of_nonneg_right (hT b) (prod_nonneg fun _ _ => abs_nonneg _)

end GraphClustering.Path.Tree
end

