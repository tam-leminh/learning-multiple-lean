module

public import EmpiricalEdges

/-! Average the two degree polynomials over all common neighbours. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {i j : Fin n} {x : Fin n → Label ℓ} {u v : Label ℓ}


theorem two_prod (h : i ≠ j) (f : Fin n → ℂ) :
    ∏ k, f k = f i * f j * ∏ k ∈ outside i j, f k := by
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [h.symm]),outside,mul_assoc]

theorem outside_card (h : i ≠ j) : (outside i j).card = n-2 := by
  rw [outside,card_erase_of_mem (show j ∈ univ.erase i by simp [h.symm]),
    card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
  omega

theorem pair_indicator {X : Type} [Fintype X] [DecidableEq X]
    (p f : X → ℂ) (h : i ≠ j) (u v : X) :
    ∑ x : Fin n → X, (if x i = u ∧ x j = v then
      (∏ k, p (x k)) * (∏ k ∈ outside i j, f (x k)) else 0) =
      p u * p v * (∑ y, p y*f y)^(n-2) := by
  let g (k : Fin n) (y : X) :=
    if k = i then (if y = u then p y else 0)
    else if k = j then (if y = v then p y else 0)
    else p y*f y
  have hx (x : Fin n → X) :
      ∏ k ∈ outside i j, g k (x k) =
        (∏ k ∈ outside i j, p (x k)) * (∏ k ∈ outside i j, f (x k)) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun k hk => ?_
    simp [g,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  have hh (x : Fin n → X) :
      (if x i = u ∧ x j = v then
      (∏ k, p (x k)) * (∏ k ∈ outside i j, f (x k)) else 0) = ∏ k, g k (x k) := by
    rw [two_prod h (fun k => p (x k)),two_prod h (fun k => g k (x k)),hx]
    by_cases hi : x i = u <;> by_cases hj : x j = v <;> simp [g,h.symm,hi,hj,mul_assoc]
  simp_rw [hh]
  rw [← Fintype.prod_sum (κ := fun _ => X) g,two_prod h]
  have he : (∏ k ∈ outside i j, ∑ y, g k y) =
      ∏ _k ∈ outside i j, ∑ y, p y*f y := by
    refine prod_congr rfl fun k hk => ?_
    simp [g,(mem_erase.mp hk).1,(mem_erase.mp (mem_erase.mp hk).2).1]
  rw [he,prod_const,outside_card h]
  simp [g,h.symm]

theorem stars_average {X : Type} [Fintype X] [DecidableEq X]
    (p : X → ℂ) (F : X → X → ℂ) (f : X → X → X → ℂ) (h : i ≠ j) :
    ∑ x : Fin n → X, (∏ k, p (x k)) * F (x i) (x j) *
      (∏ k ∈ outside i j, f (x i) (x j) (x k)) =
      ∑ u, ∑ v, p u * p v * F u v * (∑ y, p y*f u v y)^(n-2) := by
  let a (x : Fin n → X) (u v : X) := F u v * (if x i = u ∧ x j = v then
      (∏ k, p (x k)) * (∏ k ∈ outside i j, f u v (x k)) else 0)
  have ha (x : Fin n → X) :
      (∏ k, p (x k)) * F (x i) (x j) * (∏ k ∈ outside i j, f (x i) (x j) (x k)) =
      ∑ u, ∑ v, a x u v := by
    simp [a,ite_and,mul_ite]
    ring
  simp_rw [ha]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [show (∑ x, a x u v) = F u v * (p u * p v * (∑ y, p y * f u v y)^(n-2)) by
    unfold a; rw [← mul_sum,pair_indicator p _ h]]
  ring

def star (η : Param ℓ) (τ : ℝ) (n : ℕ) (u v : Label ℓ) (s t : ℂ) :=
  ∑ w, (labelWeight η w:ℂ) *
    (trial (link η τ n u w) s * trial (link η τ n v w) t)

def pairGen (η : Param ℓ) (τ : ℝ) (n : ℕ) (u v : Label ℓ) (s t : ℂ) :=
  trial (link η τ n u v) (s*t) * (star η τ n u v s t)^(n-2)

end GraphClustering.Empirical
end
