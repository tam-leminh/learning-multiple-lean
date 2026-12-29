module

public import RowStatsBase
public import EmpiricalLaw

/-! Exact first and second moment estimates for independent finite coordinates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] {W : ι → X → ℝ} {k j : ι}
variable {x : Fin n → Label ℓ} {τ : ℝ} {i : Fin n}


theorem coord (h : ∀ i, ∑ y, W i y = 1) (k : ι) (f : X → ℝ) :
    (∑ x : ι → X, (∏ i, W i (x i)) * f (x k)) = ∑ y, W k y * f y := by
  let F := fun i y => W i y * if i = k then f y else 1
  have hf (x : ι → X) : ∏ i, F i (x i) = (∏ i, W i (x i)) * f (x k) := by
    simp only [F,prod_mul_distrib]
    simp
  simp_rw [← hf]
  rw [← Fintype.prod_sum (κ := fun _ => X) F,prod_eq_single k]
  · simp [F]
  · intro i _ hi
    simp [F,hi,h]
  · simp

theorem two_coord (h : ∀ i, ∑ y, W i y = 1) (hne : k ≠ j) (f g : X → ℝ) :
    (∑ x : ι → X, (∏ i, W i (x i)) * (f (x k) * g (x j))) =
      (∑ y, W k y * f y) * (∑ y, W j y * g y) := by
  let F := fun i y => W i y * ((if i = k then f y else 1) * if i = j then g y else 1)
  have hf (x : ι → X) : ∏ i, F i (x i) = (∏ i, W i (x i)) * (f (x k) * g (x j)) := by
    simp only [F,prod_mul_distrib]
    simp
  simp_rw [← hf]
  rw [← Fintype.prod_sum (κ := fun _ => X) F, ← mul_prod_erase _ _ (mem_univ k)]
  congr 1
  · simp [F,hne]
  rw [prod_eq_single j]
  · simp [F,hne.symm]
  · intro i hi hij
    simp [F,(mem_erase.mp hi).1,hij,h]
  · simp [hne.symm]

theorem pair_coord (h : ∀ i, ∑ y, W i y = 1) (hne : k ≠ j) (f : X → X → ℝ) :
    (∑ x : ι → X, (∏ i, W i (x i)) * f (x k) (x j)) =
      ∑ y, W k y * ∑ z, W j z * f y z := by
  calc
    _ = ∑ y, ∑ x : ι → X, (∏ i, W i (x i)) * ((if x k = y then 1 else 0) * f y (x j)) := by
      rw [sum_comm]
      simp
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      rw [two_coord h hne (fun u => if u = y then 1 else 0) (f y)]
      simp

def termAt (i : Fin n) (e : Edge n) (b : Bool) : ℝ :=
  if touch i e ∧ b = true then 1 else 0

def probAt (i : Fin n) (q : Edge n → ℝ) (e : Edge n) :=
  if touch i e then q e else 0

theorem degree_sum (G : Graph n) (i : Fin n) :
    (degree G i : ℝ) = ∑ e, termAt i e (G e) := by
  simp [degree,termAt,touch]

theorem term_mean (i : Fin n) (q : Edge n → ℝ) (e : Edge n) :
    (∑ b, coin (q e) b * termAt i e b) = probAt i q e := by
  by_cases h : touch i e <;> simp [coin,termAt,probAt,h]

theorem expected (i : Fin n) (q : Edge n → ℝ) :
    edgeAvg q (fun G => (degree G i : ℝ)) = ∑ e, probAt i q e := by
  unfold edgeAvg
  simp_rw [degree_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  exact (coord (W := fun e => coin (q e)) (fun _ => coin_total _) e (termAt i e)).trans
    (term_mean i q e)

theorem star_total (i : Fin n) (F : Edge n → ℝ) :
    (∑ e : Edge n, if e.1 < e.2 ∧ touch i e then F e else 0) =
      ∑ k ∈ univ.erase i, F (Empirical.orient i k) := by
  rw [← sum_filter]
  symm
  refine sum_bij (fun j _ => Empirical.orient i j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j hj
    have h := (mem_erase.mp hj).1
    unfold Empirical.orient
    split
    · simp_all [touch]
    · simp [show j < i by omega,touch]
  · intro j hj k hk he
    have h := (mem_erase.mp hj).1
    unfold Empirical.orient at he
    split_ifs at he <;> simp_all
  · rintro ⟨j,k⟩ hjk
    simp only [mem_filter,mem_univ,true_and,touch] at hjk
    obtain ⟨h,rfl | rfl⟩ := hjk
    · exact ⟨k,by simp [h.ne'],ite_eq_left h⟩
    · exact ⟨j,by simp [h.ne],ite_eq_right h.not_gt⟩


theorem degree_eq (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (i : Fin n) :
    edgeAvg (edgeRate η τ x) (fun g => (degree g i : ℝ)) =
      ∑ j ∈ univ.erase i, Empirical.link η τ n (x i) (x j) := by
  rw [expected]
  have h : (∑ e, probAt i (edgeRate η τ x) e) =
      ∑ j ∈ univ.erase i, Empirical.link η τ n (x (Empirical.orient i j).1)
        (x (Empirical.orient i j).2) := by
    rw [← star_total i (fun e => Empirical.link η τ n (x e.1) (x e.2))]
    refine sum_congr rfl fun e _ => ?_
    unfold probAt edgeRate Empirical.link
    split_ifs <;> simp_all
  simp only [h,Empirical.oriented_rate]

theorem squared (q : Edge n → ℝ) (i : Fin n) :
    edgeAvg q (fun G => (degree G i : ℝ)^2) ≤
      (∑ e, probAt i q e)^2 + ∑ e, probAt i q e := by
  have ht (e f : Edge n) :
      edgeAvg q (fun G => termAt i e (G e) * termAt i f (G f)) ≤
      probAt i q e * probAt i q f + (if f = e then probAt i q e else 0) := by
    have h (e : Edge n) : ∑ y, coin (q e) y = 1 := coin_total _
    by_cases hej : f = e
    · subst f
      have hh (b : Bool) : termAt i e b * termAt i e b = termAt i e b := by
        unfold termAt
        split <;> simp
      simp_rw [hh]
      rw [edgeAvg,coord (W := fun e => coin (q e)) h e (termAt i e),term_mean,ite_true]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    rw [edgeAvg,two_coord (W := fun e => coin (q e)) h (Ne.symm hej) (termAt i e) (termAt i f),
      term_mean,term_mean,ite_eq_right hej,add_zero]
  unfold edgeAvg
  simp_rw [degree_sum,sq,sum_mul_sum,mul_sum]
  rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  rw [sum_comm]
  simpa only [edgeAvg,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] using
    sum_le_sum (s := univ) fun f _ => ht e f

end GraphClustering.RowStats
end
