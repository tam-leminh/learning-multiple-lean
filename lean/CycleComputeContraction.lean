module

public import CycleComputeTranslate

/-! Lemma 31. Ordered contractions indexed by entry positions, with repetitions allowed. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


/-- Formal mixed partial derivative in an ordered tuple of coordinates. -/
def multi : {j : ℕ} → (Fin j → σ) → Module.End ℝ (Poly σ)
  | 0, _ => 1
  | _+1, b => multi (Fin.tail b) * (pderiv (b 0)).toLinearMap

omit [Fintype σ] in
@[simp]
theorem multi_zero (b : Fin 0 → σ) (P : Poly σ) : multi b P = P := rfl

omit [Fintype σ] in
theorem multi_succ {j : ℕ} (b : Fin (j+1) → σ) (P : Poly σ) :
    multi b P = multi (Fin.tail b) (pderiv (b 0) P) := rfl

omit [Fintype σ] in
theorem multi_deg {j : ℕ} (b : Fin j → σ) (P : Poly σ) :
    (multi b P).totalDegree ≤ P.totalDegree := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rw [multi_succ]
    exact (ih _ _).trans ((pd_deg ..).trans (Nat.sub_le ..))

theorem drift_pow (j : ℕ) (a : σ → ℝ) (P : Poly σ) :
    (drift a ^ j) P = ∑ b : Fin j → σ, (∏ i, a (b i)) • multi b P := by
  induction j generalizing P with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp, drift_apply, map_sum,
      ← (Fin.consEquiv (fun _ : Fin (j+1) => σ)).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, ih, smul_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [smul_smul, Fin.prod_univ_succ, multi_succ]
    simp

theorem multi_ep {j : ℕ} (b : Fin j → σ) (a : σ → ℝ) (n : ℕ) :
    multi b (ep (linForm a) n) =
      if j ≤ n then (∏ i, a (b i)) • ep (linForm a) (n-j) else 0 := by
  induction j generalizing n with
  | zero => simp
  | succ j ih =>
    rw [multi_succ]
    cases n with
    | zero => simp
    | succ n =>
      rw [ep_pd, linForm_pd, ← smul_eq_C_mul, map_smul, ih, Fin.prod_univ_succ]
      simp only [Nat.succ_le_succ_iff, Nat.succ_sub_succ_eq_sub, Fin.tail_def, smul_ite,
        smul_smul, smul_zero]

variable [DecidableEq σ]

/-- The order-j cross contraction of two Wick-corrected factors. -/
def contraction (y : σ → ℝ) (P : Poly σ) (j : ℕ) : Poly σ →ₗ[ℝ] ℝ :=
  ((-1:ℝ)^j / j.factorial) • ∑ b : Fin j → σ, W y (multi b P) • (W y).comp (multi b)

theorem contraction_apply (y : σ → ℝ) (P Q : Poly σ) (j : ℕ) :
    contraction y P j Q = (-1:ℝ)^j / j.factorial *
      ∑ b : Fin j → σ, W y (multi b P) * W y (multi b Q) := by
  simp [contraction]

theorem contraction_ep (y : σ → ℝ) (P : Poly σ) (a : σ → ℝ) (n j : ℕ) (h : j ≤ n) :
    contraction y P j (ep (linForm a) n) =
      PowerSeries.coeff j (trans a y P) * PowerSeries.coeff (n-j) (expo a y 1) := by
  rw [contraction_apply, trans_coeff, expo_coeff, one_mul, drift_pow, map_sum, mul_assoc,
    sum_mul]
  refine congrArg (fun z => (-1:ℝ)^j / j.factorial * z) ?_
  refine sum_congr rfl fun b _ => ?_
  rw [multi_ep, ite_eq_left h, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem contraction_ep_zero (y : σ → ℝ) (P : Poly σ) (a : σ → ℝ) (n j : ℕ) (h : n < j) :
    contraction y P j (ep (linForm a) n) = 0 := by
  simp only [contraction_apply, multi_ep, ite_eq_right (not_le.mpr h), map_zero, mul_zero,
    sum_const_zero]

theorem contraction_ep_vanish (y : σ → ℝ) (P : Poly σ) (a : σ → ℝ) (n j d : ℕ)
    (h : (drift a ^ d) P = 0) (hj : d ≤ j) : contraction y P j (ep (linForm a) n) = 0 := by
  rcases le_or_gt j n with hn|hn
  · rw [contraction_ep y P a n j hn, trans_coeff]
    have hh : (drift a ^ j) P = 0 := by
      rw [← Nat.sub_add_cancel hj, pow_add, mul_apply_eq_comp, h, map_zero]
    rw [hh, map_zero, mul_zero, zero_mul]
  · exact contraction_ep_zero y P a n j hn

theorem W_product_ep (y : σ → ℝ) (P : Poly σ) (a : σ → ℝ) (n d : ℕ)
    (h : (drift a ^ d) P = 0) :
    W y (P * ep (linForm a) n) = ∑ j ∈ range d, contraction y P j (ep (linForm a) n) := by
  rw [← expo_coeff, translate, mul_comm, coeff_mul_range]
  trans ∑ j ∈ range (n+1), contraction y P j (ep (linForm a) n)
  · refine sum_congr rfl fun j hj => ?_
    exact (contraction_ep _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hj))).symm
  rcases le_total (n+1) d with hd|hd
  · exact sum_subset (range_mono hd) fun j _ hj =>
      contraction_ep_zero _ _ _ _ _ (by simp at hj; omega)
  · exact (sum_subset (range_mono hd) fun j _ hj =>
      contraction_ep_vanish _ _ _ _ _ d h (by simpa using hj)).symm

theorem W_product_sum {τ : Type} [Fintype τ] (y : σ → ℝ) (P Q : Poly σ)
    (a : τ → σ → ℝ) (w : τ → ℝ) (n d : ℕ)
    (hQ : Q = ∑ z, w z • ep (linForm (a z)) n)
    (h : ∀ z, (drift (a z) ^ d) P = 0) :
    W y (P * Q) = ∑ j ∈ range d, contraction y P j Q := by
  rw [hQ]
  simp only [mul_sum, mul_smul_comm, map_sum, map_smul]
  rw [sum_comm (s := range d)]
  exact sum_congr rfl fun z _ => by rw [W_product_ep y P _ n d (h z), smul_sum]

end GraphClustering.Cycle.Compute
end
