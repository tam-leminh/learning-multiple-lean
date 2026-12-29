module

public import LoadMixtureBasis

/-! The finite signed expansion has an entrywise nonnegative Gram matrix. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open PairCount

variable {n : ℕ}

private def twisted (i : Fin n) (f : Fin n → Bool → ℝ) (j : Fin n) (b : Bool) :=
  if j = i then bit b * f j b else f j b

private theorem twisted_abs {f : Fin n → Bool → ℝ} (i : Fin n)
    (hf : ∀ j, |f j false| ≤ f j true) :
    ∀ j, |twisted i f j false| ≤ twisted i f j true := by
  intro j
  by_cases h : j = i <;> simp [twisted,h,bit,hf]

private theorem twisted_prod (i : Fin n) (f : Fin n → Bool → ℝ) (z : Spins n) :
    ∏ j, twisted i f j (z j) = bit (z i) * ∏ j, f j (z j) := by
  have he (j : Fin n) : twisted i f j (z j) = (if j = i then bit (z i) else 1) * f j (z j) := by
    by_cases h : j = i <;> simp [twisted,h]
  simp_rw [he,prod_mul_distrib]
  simp

/-- Each new edge contributes a nonnegative multiple of a sum with two
vertex functions multiplied by their respective spins. This leaves the
domination of the negative-spin value by the positive one unchanged. -/
private theorem positive_spin {T : Edge n → ℝ} (hT : ∀ e, 0 ≤ T e) (s : Finset (Edge n))
    (f : Fin n → Bool → ℝ) (hf : ∀ i, |f i false| ≤ f i true) :
    0 ≤ ∑ z : Spins n, (∏ e ∈ s, (1+T e*bit (z e.1)*bit (z e.2))) * ∏ i, f i (z i) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    simp only [prod_empty,one_mul,← Fintype.prod_sum (κ := fun _ => Bool) f]
    refine prod_nonneg fun i _ => ?_
    rw [Fintype.sum_bool]
    linarith [(abs_le.mp (hf i)).1]
  | @insert e s he ih =>
    let g := twisted e.1 (twisted e.2 f)
    have h₁ := ih f hf
    have h₂ := ih g (twisted_abs _ (twisted_abs _ hf))
    apply (add_nonneg h₁ (mul_nonneg (hT e) h₂)).trans_eq
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [prod_insert he]
    unfold g
    rw [twisted_prod,twisted_prod]
    ring

private theorem delta_apply (j : Fin 3) (f : Fin 3 → ℝ) :
    (∑ b, delta j b * f b) = if j = 0 then f 0 else f j - f 0 := by
  by_cases hj : j = 0
  · simp [delta,hj]
  simp [delta,hj,sub_mul,sum_sub_distrib]

private def factor (β : ℝ) (r s : Fin 3) (z : Bool) : ℝ :=
  ∑ j, ∑ k, delta r j * delta s k * interaction β z j k

private theorem factor_formula (β : ℝ) (r s : Fin 3) (z : Bool) :
    factor β r s z =
      if r = 0 then (if s = 0 then 1 else 0)
      else if s = 0 then 0 else interaction β z r s - 1 := by
  unfold factor
  simp only [mul_assoc,← mul_sum,delta_apply]
  by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> simp [hr,hs,interaction]

private theorem factor_abs {β : ℝ} (hb : 0 ≤ β) (r s : Fin 3) :
    |factor β r s false| ≤ factor β r s true := by
  rw [factor_formula,factor_formula]
  by_cases hr : r = 0
  · by_cases hs : s = 0 <;> simp [hr,hs]
  by_cases hs : s = 0
  · simp [hr,hs]
  simp only [hr,hs,ite_false,interaction,bit,Bool.false_eq_true,ite_true,mul_one,
    mul_neg,neg_mul]
  rw [abs_le]
  constructor
  · linarith only [add_one_le_exp (β * √(r.val:ℝ) * √(s.val:ℝ)),
      add_one_le_exp (-(β * √(r.val:ℝ) * √(s.val:ℝ)))]
  gcongr
  exact neg_le_self (by positivity)

private theorem gram_flip (T : Edge n → ℝ) (β : ℝ) (b c : Atoms n) :
    signsGram T (-β) b c = signsGram T β b c := by
  let h := fun z : Spins n => fun i => !(z i)
  have hh : Function.Involutive h := by intro z; funext i; simp [h]
  have hh' (z : Spins n) (i : Fin n) : bit (h z i) = -bit (z i) := by
    unfold h
    cases z i <;> norm_num [bit]
  apply Fintype.sum_bijective h hh.bijective
  intro z
  simp only [spinProd,interaction,hh',mul_neg,neg_mul,neg_neg]

theorem gram_positive {T : Edge n → ℝ} (hT : ∀ e, 0 ≤ T e) (β : ℝ) (r s : Atoms n) :
    0 ≤ gram (signsGram T β) (basis r) (basis s) := by
  suffices hh : ∀ x : ℝ, 0 ≤ x → 0 ≤ gram (signsGram T x) (basis r) (basis s) by
    rcases le_total 0 β with h|h
    · exact hh _ h
    have he : signsGram T (-β) = signsGram T β := funext fun b => funext (gram_flip T β b)
    simpa only [he] using hh _ (neg_nonneg.mpr h)
  intro x hx
  have h := positive_spin hT univ (fun i => factor x (r i) (s i)) (fun _ => factor_abs hx _ _)
  have hb : basis r = weights (fun i => delta (r i)) := rfl
  have hc : basis s = weights (fun i => delta (s i)) := rfl
  rw [hb,hc,gram_signs]
  apply (mul_nonneg (fair_pos n).le h).trans_eq
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc]
  rfl

end GraphClustering.LoadingPath
end
