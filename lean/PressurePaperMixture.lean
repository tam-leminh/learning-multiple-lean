module

public import PressureOriginalPairLaw

/-! Binomial decomposition of a pair histogram into uniform and residual pairs. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped Classical
namespace GraphClustering.PairCount.Paper

variable {D : Type} [Fintype D]

private def kernel (P : D × D → ℝ) : Module.End ℝ (State D → ℝ) where
  toFun := link P
  map_add' F G := by
    ext x
    simp only [link,push,Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' a F := by
    ext x
    simp only [link,push,Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

private theorem kernel_pow (P : D × D → ℝ) (m : ℕ) (F : State D → ℝ) :
    (kernel P ^ m) F = (link P)^[m] F := pow_apply_eq_iterate _ _ _

private theorem kernel_mixture {P U Q : D × D → ℝ} {p : ℝ}
    (h : ∀ j, P j = p * U j + (1-p) * Q j) :
    kernel P = p • kernel U + (1-p) • kernel Q := by
  refine LinearMap.ext fun F => ?_
  ext x
  change link P F x = p * link U F x + (1-p) * link Q F x
  simp only [link,push,h,add_mul,mul_assoc,sum_add_distrib,mul_sum]

/-- For a fixed number k of uniform pairs, average their contribution
after that of all residual pairs. The binomial factor counts the choices of indices. -/
theorem mixture_expansion (m : ℕ) (N : State D) {P U Q : D × D → ℝ} {p : ℝ}
    (h : ∀ j, P j = p * U j + (1-p) * Q j) :
    totalMass m P N =
      ∑ k ∈ range (m+1), (m.choose k:ℝ) * p^k * (1-p)^(m-k) *
        (link Q)^[m-k] ((link U)^[k] (hit N)) 0 := by
  have ht : totalMass m P N = (kernel P ^ m) (hit N) 0 := by
    rw [kernel_pow,link_sum]
    simp only [totalMass,hit,zero_add,mul_ite,mul_one,mul_zero]
  have hc : Commute (kernel U) (kernel Q) :=
    LinearMap.ext fun F => push_commute U both Q both F
  have hs : Commute (p • kernel U) ((1-p) • kernel Q) :=
    (hc.smul_left p).smul_right (1-p)
  rw [ht,kernel_mixture h,hs.add_pow,LinearMap.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul',LinearMap.smul_apply,Pi.smul_apply,nsmul_eq_mul,
    (hs.pow_pow k (m-k)).eq,smul_pow,smul_pow,mul_apply_eq_comp,
    LinearMap.smul_apply,LinearMap.smul_apply,map_smul,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,kernel_pow,kernel_pow]
  ring

private theorem residual_bound {Q : D × D → ℝ} (hq : ∀ j, 0 ≤ Q j) (hs : ∑ j, Q j = 1)
    (m : ℕ) {F : State D → ℝ} {B : ℝ} (hF : ∀ x, F x ≤ B) (x : State D) :
    (link Q)^[m] F x ≤ B := by
  induction m generalizing x with
  | zero => exact hF x
  | succ m ih =>
    rw [Function.iterate_succ_apply',link,push]
    exact (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (ih (x + both j)) (hq j)).trans_eq
      (by rw [← sum_mul,hs,one_mul])

private theorem iid_iterate (a : D → ℝ) (k : ℕ) (F : State D → ℝ) :
    (link (iid a))^[k] F = (step a)^[2*k] F := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',ih,Nat.mul_succ,Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    exact funext (iid_step a _)

private theorem uniform_bound (k : ℕ) (N x : State Color) {C : ℝ} (hC : 0 < C)
    (hu : ∀ s : ℕ, ∀ M : State Color, (∑ i, M i = s) →
      atom (Original.biased 0) s M ≤ C / (√(s+1:ℝ))^3) :
    (link (iid (Original.biased 0)))^[k] (hit N) x ≤ C / (√(2*(k:ℝ)+1))^3 := by
  rw [iid_iterate]
  by_cases h : ∃ f : Fin (2*k) → Color, x + hist f = N
  · obtain ⟨f,hf⟩ := h
    have ha (i : Color) : 0 ≤ Original.biased 0 i := by norm_num [Original.biased,factor]
    refine (step_atom_le ha N x (2*k) (hist f) hf).trans ?_
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      hu (2*k) (hist f) (by rw [hist_sum,Fintype.card_fin])
  · push Not at h
    rw [step_sum]
    simp only [hit,ite_eq_right (h _),mul_zero,sum_const_zero]
    positivity

/-- Condition on the uniform-pair count and the remaining colors. A prescribed
total histogram requires at most one histogram of the uniform colors. -/
theorem mixture_bound (m : ℕ) (N : State Color) {p : ℝ} (hp : 0 < p) (hp' : p < 1)
    {P : Color × Color → ℝ} (hP : ∑ j, P j = 1)
    (h : ∀ j, p * iid (Original.biased 0) j ≤ P j) {C : ℝ} (hC : 0 < C)
    (hu : ∀ s : ℕ, ∀ M : State Color, (∑ i, M i = s) →
      atom (Original.biased 0) s M ≤ C / (√(s+1:ℝ))^3) :
    totalMass m P N ≤ C * (∑ k ∈ range (m+1),
      (m.choose k:ℝ) * p^k * (1-p)^(m-k) * (1/(√(2*(k:ℝ)+1))^3)) := by
  let U := iid (Original.biased 0)
  let Q := fun j => (P j - p * U j) / (1-p)
  have hr := sub_pos.mpr hp'
  have hq (j) : 0 ≤ Q j := div_nonneg (sub_nonneg.mpr (h j)) hr.le
  have hi : ∑ j, U j = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [U,iid,← mul_sum,Original.biased_sum,mul_one]
  have hs : ∑ j, Q j = 1 := by
    unfold Q
    rw [← sum_div,sum_sub_distrib,hP,← mul_sum,hi,mul_one,div_self hr.ne']
  have hh (j) : P j = p * U j + (1-p) * Q j := by
    unfold Q
    rw [mul_div_cancel₀ _ hr.ne',add_sub_cancel]
  rw [mixture_expansion m N hh,mul_sum]
  refine sum_le_sum fun k _ => ?_
  have ht := residual_bound hq hs (m-k) (fun x => uniform_bound k N x hC hu) 0
  refine (mul_le_mul_of_nonneg_left ht (by positivity :
    0 ≤ (m.choose k:ℝ) * p^k * (1-p)^(m-k))).trans_eq ?_
  ring

end GraphClustering.PairCount.Paper
end
