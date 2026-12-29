module

public import PressureOriginalFTC
public import EmpiricalPowers

/-! The manuscript's empirical restriction implies the four simultaneous
moment inequalities used in the conditional pressure calculation. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Pressure.Original

open MeasureTheory Real Finset LocalLaw PairTest Degree
open Empirical (deg pMoment)

variable {ℓ n : ℕ} [NeZero ℓ] {P : Population ℓ} {v : Vertex n ℓ} {ε A K : ℝ}

private theorem close_of_derivative {f g : ℕ → ℝ → ℝ}
    (he : Emp P v ε) (hn : 0 < n) (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (hA : 0 ≤ A)
    (hd : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → HasDerivWithinAt (f k) (g k t) (Set.Icc 0 (√2)) t)
    (hc : ∀ k, ContinuousOn (g k) (Set.Icc (0:ℝ) (√2)))
    (h0 : ∀ k, |f k 0| ≤ A)
    (hg : ∀ k t, t ∈ Set.Icc (0:ℝ) (√2) → |g k t| ≤ A) :
    Close (deg v) (fun i => f (deg v i) (root v.2 i))
      (fun k => mass P.η k * ∫ z, f k z ∂given P k) (A * n * ε) := by
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hf (k : ℕ) : ContinuousOn (f k) (Set.Icc (0:ℝ) (√2)) :=
    fun t ht => (hd k t ht).continuousWithinAt
  intro S
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he S) (by positivity : 0 ≤ A * n))
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  have hs : slice (deg v) (fun i => f (deg v i) (root v.2 i)) k =
      FTC.sample v k (f k) := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hh : deg v i = k <;> simp [hh, root]
  have h₁ := FTC.per_degree P k hv (hd k) (hc k) (h0 k) (hg k)
  rw [FTC.population_eq P k (hf k)] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ hnr.le
  rw [← abs_of_pos hnr, ← abs_mul, abs_of_pos hnr, mul_sub,
    mul_inv_cancel_left₀ hnr.ne'] at h₂
  rw [hs]
  have hk : scale k ≤ (1 + (k:ℝ))^2 := by
    unfold scale
    linarith only [Nat.cast_nonneg (α := ℝ) k]
  exact (mul_le_mul hk h₂ (abs_nonneg _) (by positivity)).trans_eq (by ring)

private theorem centered_power (he : Emp P v ε) (hn : 0 < n)
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (r : ℕ) (hr : r ≤ 4) :
    Close (deg v) (fun i => root v.2 i ^ r - pMoment P r (deg v i))
      (fun _ => 0) (32 * n * ε) := by
  let f (k : ℕ) (x : ℝ) := x^r - pMoment P r k
  let g (_ : ℕ) (x : ℝ) := (r:ℝ) * x^(r-1)
  have hd (k : ℕ) (t : ℝ) : HasDerivAt (f k) (g k t) t := by
    simpa only [f,g,mul_one] using
      (((hasDerivAt_id' t).fun_pow r).sub_const (pMoment P r k))
  have h₀ (k : ℕ) : |f k 0| ≤ 32 := by
    have hm := Empirical.moment_bound ⟨le_rfl,Real.sqrt_nonneg 2⟩ r hr
    exact (abs_sub _ _).trans ((add_le_add hm (Empirical.power_le P r hr k)).trans
      (by norm_num))
  have hg (k : ℕ) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (√2)) : |g k t| ≤ 32 := by
    unfold g
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (by exact_mod_cast hr : (r:ℝ) ≤ 4)
      (Empirical.moment_bound ht (r-1) (by omega)) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  have hm := close_of_derivative (f := f) (g := g) he hn hv (by norm_num : (0:ℝ) ≤ 32)
    (fun k t _ => (hd k t).hasDerivWithinAt) (fun _ => by unfold g; fun_prop) h₀ hg
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  have hz (k : ℕ) : mass P.η k * (∫ z, f k z ∂given P k) = 0 := by
    have := given_prob hδ hη k
    rw [show f k = fun z => z^r - pMoment P r k from rfl,
      integral_sub (loading_integrable (given_support _ _) (by fun_prop)) (integrable_const _)]
    simp [pMoment]
  simpa only [hz] using hm

/-- One empirical tail restriction controls the count and the first,
second and fourth centered moments with a common loss of 32. -/
theorem Emp.good (he : Emp P v ε) (hn : 0 < n)
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) :
    Good P.η (given P) (deg v) (root v.2) (32 * n * ε) := by
  refine ⟨fun i => ⟨sqrt_nonneg _, sqrt_le_sqrt (hv i).2⟩, ?_, ?_,
    centered_power he hn hv 2 (by decide), centered_power he hn hv 4 (by decide)⟩
  · have ht := close_of_derivative (f := fun _ _ => 1) (g := fun _ _ => 0)
      he hn hv (by norm_num : (0:ℝ) ≤ 32)
      (fun _ t _ => (hasDerivAt_const t (1:ℝ)).hasDerivWithinAt)
      (fun _ => continuousOn_const) (fun _ => by norm_num) (fun _ _ _ => by norm_num)
    obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
    let _ := given_prob hδ hη
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using ht
  · simpa only [pMoment, pow_one, Pressure.first] using centered_power he hn hv 1 (by decide)

theorem Emp.good_sqrt (he : Emp P v (K / √n)) (hn : 0 < n)
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) :
    Good P.η (given P) (deg v) (root v.2) (32 * K * √n) := by
  have hs := he.good hn hv
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  rwa [show 32 * (n:ℝ) * (K / √n) = 32 * K * √n by
    field_simp
    rw [Real.sq_sqrt hnr.le]
    ring] at hs

end GraphClustering.Pressure.Original
end
