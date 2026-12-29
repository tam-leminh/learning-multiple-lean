module

public import DegreeGraph
public import EmpiricalCauchy

/-! Joint generating function of two degrees conditional on all labels. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {i j : Fin n} {x : Fin n → Label ℓ} {u v : Label ℓ}


def link (η : Param ℓ) (τ : ℝ) (n : ℕ) (u v : Label ℓ) :=
  η.2 u.1 * η.2 v.1 * (if u.2 = v.2 then 1+τ else 1-τ) / (mean η*n)

def trial (p : ℝ) (s : ℂ) := 1+p*(s-1)

abbrev touch (i : Fin n) (e : Edge n) := e.1 = i ∨ e.2 = i

def power (i : Fin n) (e : Edge n) (z : ℂ) := if touch i e then z else 1

def outside (i j : Fin n) := (univ.erase i).erase j

theorem link_symm (η : Param ℓ) (τ : ℝ) (n : ℕ) (u v : Label ℓ) :
    link η τ n u v = link η τ n v u := by
  rw [link,link,mul_comm (η.2 u.1)]
  by_cases h : u.2 = v.2
  · simp [h]
  · simp [h,Ne.symm h]

theorem edge_product (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (i j : Fin n) (s t : ℂ) :
    ∑ g : Graph n, (↑(∏ e, coin (edgeRate η τ x e) (g e)):ℂ)*s^(degree g i)*t^(degree g j) =
      ∏ e : Edge n, if e.1 < e.2 then
        trial (link η τ n (x e.1) (x e.2)) (power i e s*power j e t) else 1 := by
  let F (e : Edge n) (b : Bool) :=
    (coin (edgeRate η τ x e) b:ℂ)*s^(if touch i e ∧ b then 1 else 0 : ℕ)*
      t^(if touch j e ∧ b then 1 else 0 : ℕ)
  calc
    _ = ∑ g : Graph n, ∏ e, F e (g e) := by
      simp only [F,degree,touch,Complex.ofReal_prod,prod_mul_distrib,prod_pow_eq_pow_sum]
    _ = ∏ e : Edge n, ∑ b, F e b := (Fintype.prod_sum (κ := fun _ => Bool) F).symm
    _ = _ := by
      refine prod_congr rfl fun e _ => ?_
      by_cases h : e.1 < e.2
      · rw [Fintype.sum_bool]
        simp only [F,coin,edgeRate,ite_eq_left h,ite_true,ite_false,Bool.false_eq_true,
          and_true,and_false,pow_zero,mul_one,Complex.ofReal_sub,Complex.ofReal_one,power]
        unfold trial link
        split_ifs <;> ring
      · simp [F,coin,edgeRate,h]

def orient (i k : Fin n) : Edge n := if i < k then (i,k) else (k,i)

theorem star_product (i : Fin n) (F : Edge n → ℂ) :
    (∏ e : Edge n, if e.1 < e.2 ∧ touch i e then F e else 1) =
      ∏ k ∈ univ.erase i, F (orient i k) := by
  rw [← prod_filter]
  symm
  refine prod_bij (fun j _ => orient i j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have h := (mem_erase.mp hj).1
    unfold orient
    split
    · simp_all [touch]
    · simp [show j < i by omega,touch]
  · intro j hj k hk he
    have h := (mem_erase.mp hj).1
    unfold orient at he
    split_ifs at he <;> simp_all
  · rintro ⟨j,k⟩ hjk
    simp only [mem_filter,mem_univ,true_and,touch] at hjk
    obtain ⟨h,rfl | rfl⟩ := hjk
    · exact ⟨k,by simp [h.ne'],ite_eq_left h⟩
    · exact ⟨j,by simp [h.ne],ite_eq_right h.not_gt⟩

theorem oriented_rate (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (i j : Fin n) :
    link η τ n (x (orient i j).1) (x (orient i j).2) =
      link η τ n (x i) (x j) := by
  unfold orient
  split
  · rfl
  · exact link_symm _ _ _ _ _

theorem touch_orient (h : i ≠ j) (k : Fin n) : touch j (orient i k) ↔ k = j := by
  unfold orient
  split <;> simp [touch,h]

theorem split_edge (i j : Fin n) (s t : ℂ) (p : ℝ) (e : Edge n) :
    (if e.1 < e.2 then trial p (power i e s*power j e t) else 1) =
    (if e.1 < e.2 ∧ touch i e then trial p (s*power j e t) else 1) *
    (if e.1 < e.2 ∧ touch j e then trial p (if touch i e then 1 else t) else 1) := by
  by_cases h : e.1 < e.2 <;> by_cases hi : touch i e <;> by_cases hj : touch j e <;>
    simp [h,hi,hj,power,trial]

theorem degree_pair (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ)
    (h : i ≠ j) (s t : ℂ) :
    ∑ g : Graph n, (↑(∏ e, coin (edgeRate η τ x e) (g e)):ℂ)*s^(degree g i)*t^(degree g j) =
      trial (link η τ n (x i) (x j)) (s*t) *
      ∏ k ∈ outside i j, trial (link η τ n (x i) (x k)) s *
        trial (link η τ n (x j) (x k)) t := by
  rw [edge_product]
  simp only [split_edge i j s t,prod_mul_distrib,star_product,oriented_rate]
  simp only [power,
    touch_orient h,touch_orient h.symm]
  rw [← mul_prod_erase _ _ (show j ∈ (univ : Finset (Fin n)).erase i by simp [h.symm]),
    ← mul_prod_erase _ _ (show i ∈ (univ : Finset (Fin n)).erase j by simp [h])]
  simp only [ite_true,show ∀ p, trial p 1 = 1 by simp [trial],one_mul,mul_assoc]
  rw [show (univ.erase j).erase i = (univ.erase i).erase j from erase_right_comm,outside]
  congr 1
  congr 1
  · refine prod_congr rfl fun k hk => ?_
    simp [(mem_erase.mp hk).1]
  · refine prod_congr rfl fun k hk => ?_
    simp [(mem_erase.mp (mem_erase.mp hk).2).1]

end GraphClustering.Empirical
end
