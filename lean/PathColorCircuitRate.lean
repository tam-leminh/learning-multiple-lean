module

public import PathColorCircuitBound
public import PathColorPolynomial

/-! Appendix N, Step 7. Growth of the palette tables at the manuscript
cutoff. With n trials the probability of any missing color is smaller
than every inverse polynomial even after all polynomial repetitions. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Cycle.Compute
open scoped Classical
namespace GraphClustering.Path.Color

open Filter Real
open scoped Topology
variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}
variable {B : ℝ}


theorem table_length_power (hB : 0 < B) (hB' : B < 1) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, previousFails B n L →
      L+1 ≤ n ∧ 2^(L+1) ≤ n^a := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hB.le hB'
  obtain ⟨m,hm⟩ := (ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 2⁻¹))).exists
  have he : B^(3*m) ≤ (2:ℝ)⁻¹ := (pow_le_pow_of_le_one hB.le hB'.le (by omega : m ≤ 3*m)).trans hm
  refine ⟨m+2,?_⟩
  have hd := tendsto_pow_const_div_const_pow_of_one_lt (m+2) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 2, hd.eventually (ge_mem_nhds zero_lt_one)] with n hn hn'
  intro L hL
  have hh : 2^(L-1) ≤ n^m := by
    by_cases h : 1 < L
    · have hz := one_le_pow₀ (n := m) (hL h).le
      rw [mul_pow, ← pow_mul, show 3*(L-1)*m = 3*m*(L-1) by ring, pow_mul] at hz
      have hu := hz.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) he (L-1)) (by positivity))
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)] at hu
      exact_mod_cast hu
    · rw [show L-1 = 0 by omega, pow_zero]
      exact Nat.one_le_pow _ _ (by omega)
  have hpow : 2^(L+1) ≤ n^(m+2) := by
    rw [pow_add n]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) (show L+1 ≤ (L-1)+2 by omega)).trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul hh (Nat.pow_le_pow_left hn _)
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hpow.trans ?_), hpow⟩
  exact_mod_cast (div_le_one (by positivity : 0 < (2:ℝ)^n)).mp hn'

theorem bitError_small (K : ℕ) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, L+1 ≤ n → bitError n L (n^K) n ≤ (n:ℝ)^(-M) := by
  let m := ⌈M⌉₊
  have hd := tendsto_pow_const_div_const_pow_of_one_lt (K+2+m) (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 0, hd.eventually (ge_mem_nhds zero_lt_one)] with n hn hn'
  intro L hL
  have ht : ((n:ℝ)^m)⁻¹ ≤ (n:ℝ)^(-M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (neg_le_neg (Nat.le_ceil M))
  have hl : (L:ℝ) ≤ n := by exact_mod_cast (show L ≤ n by omega)
  refine le_trans ?_ ht
  rw [bitError, Nat.cast_pow, ← one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  refine le_trans ?_ ((div_le_one (by positivity : 0 < (2:ℝ)^n)).mp hn')
  rw [pow_add, pow_add]
  calc
    _ ≤ n * (n:ℝ) * n^K * n^m := by gcongr
    _ = _ := by ring

theorem bitProgram_bounds (hB : 0 < B) (hB' : B < 1) (K : ℕ) (M : ℝ) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, previousFails B n L →
      bitCount n L (n^K) n + approxCost n L (n^K) (trialCost L n) ≤ 29*n^P ∧
      bitError n L (n^K) n ≤ (n:ℝ)^(-M) := by
  obtain ⟨a,ha⟩ := table_length_power hB hB'
  refine ⟨K+a+8,?_⟩
  filter_upwards [ha,bitError_small K M] with n hn he
  intro L hL
  obtain ⟨hl,hp⟩ := hn L hL
  exact ⟨total_bit_cost K hl hp, he L hl⟩

end GraphClustering.Path.Color
end
