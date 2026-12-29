module

public import CycleFixedVarianceShift
public import CycleFixedNoise

/-! A finite-order variance estimate for the score used in Proposition 3.
The constant is independent of both dimensions, the symmetric matrix, and
the deterministic shift. No rank or normalization condition is imposed. -/

@[expose] public section
open ProbabilityTheory Matrix Finset
namespace GraphClustering.Cycle
noncomputable section

variable {n p D M k : ℕ} {d : ℝ}

def fixedNoiseConstant (D k : ℕ) : ℝ :=
  if hk : k ≠ 0 then
    letI : NeZero k := ⟨hk⟩
    ∑ _ : IncompletePair k, (1 / (2*(k : ℝ))) * (1 / (2*(k : ℝ))) *
      ((D : ℝ)^(3*k+1) * (D : ℝ)^(3*(2*k)))
  else 0

theorem fixed_noise_bound [NeZero n] [NeZero p]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hrow : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hw : ∀ i j, |H i j| ≤ (D : ℝ))
    (hD : 1 ≤ D) (hnp : n ≤ D*p) (hpn : p ≤ D*n)
    (hd : 1 ≤ d) (hk : k ∈ Icc 3 M) :
    incompleteTerm (Fin p) (fun _ => 1) (fun _ => 1) H H k ≤
      fixedNoiseConstant D k * (d^(4*M) / n) := by
  have hN : 0 < cycleScale (Fin n) (Fin p) := by
    unfold cycleScale
    positivity
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  have hk' : k ≠ 0 := by omega
  let _ : NeZero k := ⟨hk'⟩
  have hscale := fixed_scale_bound hD (NeZero.pos n) hnp hd
    (by omega : 1 ≤ 2*k) (Nat.zero_le _) (by omega : 2*k ≤ 2*M)
  simp only [Nat.add_zero, Nat.mul_zero, pow_zero, mul_one] at hscale
  rw [incompleteTerm, fixedNoiseConstant, dite_eq_left hk', dite_eq_left hk', sum_mul]
  refine sum_le_sum fun σ _ => ?_
  rw [mul_assoc _ _ (d^(4*M) / n)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (le_abs_self _).trans
  apply (incomplete_pair_bound hH hrow hw hD (Nat.le_mul_of_pos_left n hD) hpn σ).trans
  rw [div_le_iff₀ (pow_pos hN _)]
  apply (mul_le_mul_of_nonneg_left hscale (pow_nonneg (Nat.cast_nonneg D) (3*k+1))).trans
  exact le_of_eq (by ring)

def fixedVarianceConstant (M D : ℕ) : ℝ :=
  (∑ k ∈ Icc 3 M, fixedNoiseConstant D k) +
    ∑ k ∈ Icc 3 M, ∑ l ∈ Icc 3 M, (1 / (2*(k : ℝ))) * (1 / (2*(l : ℝ))) *
      fixedShiftConstant D k l

theorem fixed_variance_le [NeZero n] [NeZero p]
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm)
    (hrow : ∀ i, (univ.filter fun j => H i j ≠ 0).card ≤ D)
    (hw : ∀ i j, |H i j| ≤ (D : ℝ))
    (hD : 1 ≤ D) (hnp : n ≤ D*p) (hpn : p ≤ D*n)
    (hd : 1 ≤ d) {Y : Matrix (Fin n) (Fin p) ℝ}
    (hY : ∀ i j, |Y i j| ≤ d / Real.sqrt n) (M : ℕ) :
    variance (fun z => weightedScore M (fun _ => 1) H (noiseMatrix z + Y))
        (noise (Fin n × Fin p)) ≤
      (∑ k ∈ Icc 3 M, (trace (H * H) / n)^k / (2 * (k : ℝ))) +
        fixedVarianceConstant M D * (d^(4*M) / n) := by
  have hc : comparisonCov M (fun _ => 1) (fun _ => 1) H H =
      ∑ k ∈ Icc 3 M, (trace (H * H) / n)^k / (2 * (k : ℝ)) := by
    simp only [comparisonCov, Fintype.card_fin]
    exact sum_congr rfl fun _ _ => by ring
  rw [fixed_variance_decomp _ _ hH, hc, add_assoc, fixedVarianceConstant, add_mul]
  apply add_le_add_right
  simp only [sum_mul]
  refine add_le_add (sum_le_sum fun _ hk => fixed_noise_bound hH hrow hw hD hnp hpn hd hk)
    (sum_le_sum fun k hk => sum_le_sum fun l hl => ?_)
  obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
  obtain ⟨hl₁, hl₂⟩ := mem_Icc.mp hl
  let _ : NeZero k := ⟨by omega⟩
  let _ : NeZero l := ⟨by omega⟩
  rw [mul_assoc _ _ (d^(4*M) / n)]
  exact mul_le_mul_of_nonneg_left
    (fixed_shift_bound hH hrow hw hD hnp hpn hd (by omega : k+l ≤ 2*M) hY) (by positivity)

/-- For any fixed maximum order M and common bound D, the remainder in the
variance at a shift bounded by d/√n is at most a constant times d^(4M)/n. -/
theorem fixed_variance_bound (M D : ℕ) (hD : 1 ≤ D) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n p : ℕ}, 0 < n → 0 < p → n ≤ D * p → p ≤ D * n →
      ∀ (H : Matrix (Fin n) (Fin n) ℝ), H.IsSymm →
      (∀ i, (univ.filter (fun j => H i j ≠ 0)).card ≤ D) →
      (∀ i j, |H i j| ≤ (D : ℝ)) → ∀ (d : ℝ), 1 ≤ d →
      ∀ Y : Matrix (Fin n) (Fin p) ℝ, (∀ i j, |Y i j| ≤ d / Real.sqrt n) →
        variance (fun z => weightedScore M (fun _ => 1) H (noiseMatrix z + Y))
            (noise (Fin n × Fin p)) ≤
          (∑ k ∈ Icc 3 M, (trace (H * H) / n)^k / (2 * (k : ℝ))) + C * d^(4 * M) / n := by
  refine ⟨|fixedVarianceConstant M D| + 1, by positivity, ?_⟩
  intro n p hn hp hnp hpn H hH hrow hw d hd Y hY
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero p := ⟨hp.ne'⟩
  apply (fixed_variance_le hH hrow hw hD hnp hpn hd hY M).trans
  rw [mul_div_assoc]
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    (by have : 0 ≤ d := by linarith
        positivity)

end
end GraphClustering.Cycle
