module

public import CycleDiagChainsProduct

/-! Long components in Appendix P. The operator norm bound costs a fourth
root per internal matrix. A cube root suffices for a common bound indexed
only by the number of factors and signal endpoints. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Matrix Finset

variable {D L n : ℝ} {s : ℕ}

private theorem fourth_to_third (hD : 1 ≤ D) (hn : 1 ≤ n) :
    D^(1/4:ℝ) * n^(1/4:ℝ) ≤ D * n^(1/3:ℝ) := by
  have hD' := zero_le_one.trans hD
  have hn' := zero_le_one.trans hn
  have hd : D^(1/4:ℝ) ≤ D :=
    (Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one D)
  exact mul_le_mul hd (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))
    (by positivity) hD'

private theorem path_scale (hD : 1 ≤ D) (hn : 1 ≤ n) (L : ℝ) (s : ℕ) :
    (D*L)^2 * (D^(1/4:ℝ) * n^(1/4:ℝ))^s ≤
      D^(s+2) * L^2 * n^((((s+2:ℕ):ℝ)-2)/3) := by
  have hD' := zero_le_one.trans hD
  have hn' := zero_le_one.trans hn
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (fourth_to_third hD hn) s) (sq_nonneg (D*L))).trans_eq ?_
  rw [mul_pow, mul_pow, ← Real.rpow_mul_natCast hn', pow_add]
  rw [show (((s+2:ℕ):ℝ)-2)/3 = (1/3:ℝ) * s by push_cast; ring]
  ring

private theorem loop_scale (hD : 1 ≤ D) (hn : 1 ≤ n) (s : ℕ) :
    Real.sqrt D * n * (D^(1/4:ℝ) * n^(1/4:ℝ))^s ≤ D^(s+3) * n^(((s+3:ℕ):ℝ)/3) := by
  have hD' := zero_le_one.trans hD
  have hn' := zero_lt_one.trans_le hn
  have hs : Real.sqrt D ≤ D^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hs hn'.le)
    (pow_le_pow_left₀ (by positivity) (fourth_to_third hD hn) s)
    (by positivity) (by positivity)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hn'.le, pow_add]
  rw [show ((s+3:ℕ):ℝ)/3 = (1/3:ℝ) * s + 1 by push_cast; ring, Real.rpow_add hn',
    Real.rpow_one]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two outer matrices act on their own endpoint vectors. This
estimate allows different endpoint vectors and matrices. -/
theorem long_path (M : Fin (s+2) → Matrix ι ι ℝ) (u v : ι → ℝ)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D) (hH : ∀ i, (M i).IsSymm)
    (h4 : ∀ i, ((M i)^4).trace ≤ D * Fintype.card ι)
    (hu : Real.sqrt ((M 0 *ᵥ u) ⬝ᵥ (M 0 *ᵥ u)) ≤ D*L)
    (hv : Real.sqrt ((M (Fin.last (s+1)) *ᵥ v) ⬝ᵥ (M (Fin.last (s+1)) *ᵥ v)) ≤ D*L) :
    |contract false M u v| ≤ D^(s+2) * L^2 * (Fintype.card ι : ℝ)^((((s+2:ℕ):ℝ)-2)/3) := by
  let N : Fin s → Matrix ι ι ℝ := fun i => M i.castSucc.succ
  have hh (J : Matrix ι ι ℝ) (hj : J ∈ List.ofFn N) :
      J.IsSymm ∧ (J^4).trace ≤ D * Fintype.card ι := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨hH _, h4 _⟩
  have h := row_path_bound (zero_le_one.trans hD) (hH 0) hu hv (List.ofFn N) hh
  rw [List.length_ofFn] at h
  rw [contract_path, List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, List.prod_cons,
    List.prod_append, List.prod_singleton, ← Matrix.mul_assoc, Fin.succ_last]
  exact h.trans (path_scale hD (by exact_mod_cast hn) _ _)

/-- The first two matrices are grouped before applying Cauchy–Schwarz
against the rest of the loop. No factor commutations are used. -/
theorem long_loop (M : Fin (s+3) → Matrix ι ι ℝ) (u v : ι → ℝ)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D) (hH : ∀ i, (M i).IsSymm)
    (h2 : ∀ i, ((M i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((M i)^4).trace ≤ D * Fintype.card ι) :
    |contract true M u v| ≤ D^(s+3) * (Fintype.card ι : ℝ)^(((s+3:ℕ):ℝ)/3) := by
  let N : Fin s → Matrix ι ι ℝ := fun i => M i.succ.succ.succ
  have hh (J : Matrix ι ι ℝ) (hj : J ∈ List.ofFn N) :
      J.IsSymm ∧ (J^4).trace ≤ D * Fintype.card ι := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨hH _, h4 _⟩
  let b := (0 : Fin (s+2)).succ
  let c := (0 : Fin (s+1)).succ.succ
  have h := row_loop_bound (zero_le_one.trans hD) (hH 0) (hH b) (hH c)
    (h4 0) (h4 b) (h2 c) (List.ofFn N) hh
  rw [List.length_ofFn] at h
  rw [contract_loop, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  simp only [List.prod_cons, ← Matrix.mul_assoc]
  exact h.trans (loop_scale hD (by exact_mod_cast hn) _)

end GraphClustering.Cycle.Diag
end
