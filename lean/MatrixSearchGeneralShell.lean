module

public import MatrixSearchGeneral

/-! Dyadic shell membership, counting, early exclusion and the scalar shell conditions. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch.General

variable {j h d : ℕ} {z u C K α T ε l : ℝ}
def shell (j : ℕ) (z : ℝ) := Nat.findGreatest (fun h => (2:ℝ)^h * z ≤ 2) j

theorem shell_le (j : ℕ) (z : ℝ) : shell j z ≤ j := Nat.findGreatest_le _

theorem shell_width (j : ℕ) (hz : z ≤ 2) : (2:ℝ)^(shell j z) * z ≤ 2 :=
  Nat.findGreatest_spec (P := fun t => (2:ℝ)^t * z ≤ 2) (Nat.zero_le j) (by simpa using hz)

theorem shell_separated (h : shell j z < j) : 1/2 ≤ (2:ℝ)^(shell j z) * z := by
  by_contra! he
  have hh : (2:ℝ)^(shell j z + 1) * z ≤ 2 := by
    rw [pow_succ]
    linarith
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (P := fun t => (2:ℝ)^t * z ≤ 2) h hh)

theorem shell_exp (h : ℕ) : exp (shellScale h) = (2:ℝ)^h := by
  rw [shellScale, exp_natCast_mul, exp_log (by norm_num)]

theorem shell_cost (j h d : ℕ) (C : ℝ) :
    C * (2 / (2:ℝ)^h / (1 / (2:ℝ)^j))^d =
      C * 2^d * exp (d * (shellScale j - shellScale h)) := by
  rw [exp_natCast_mul, exp_sub, shell_exp, shell_exp, mul_assoc C, ← mul_pow]
  congr 2
  field_simp

theorem shell_radius (hle : h ≤ j) : 1 / (2:ℝ)^j ≤ 2 / (2:ℝ)^h := by
  apply le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hle))
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem early_of_far (hK : 0 < K)
    (hw : (2:ℝ)^h * z ≤ 2) (he : exp (-α * T) < K*z) :
    h ≤ upperSplit α (log (2*K)) T := by
  have hz : exp (-α * T) * (2:ℝ)^h < 2*K := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right he (by positivity))
    linarith [mul_le_mul_of_nonneg_left hw hK.le]
  have hh := Real.log_lt_log (by positivity) hz
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow] at hh
  have hu := Nat.le_ceil ((α * T + log (2*K)) / log 2)
  have hl : 0 < log 2 := Real.log_pos (by norm_num)
  have hc := (div_le_iff₀ hl).mp hu
  unfold upperSplit
  exact (Nat.cast_le (α := ℝ)).mp (le_of_mul_le_mul_right (by linarith) hl)

theorem shell_early (j : ℕ) (hz : z ≤ 2) (hK : 0 < K) (he : exp (-α * T) < K*z) :
    shell j z ≤ upperSplit α (log (2*K)) T :=
  early_of_far hK (shell_width j hz) he

theorem shell_of_distance (hle : h ≤ j) (hz : 0 ≤ z) (hu : 0 ≤ u)
    (he : 0 ≤ ε) (hp : ε ≤ l * u) (hd : u = 1 - z^2/2)
    (hw : (2:ℝ)^h * z ≤ C)
    (hc : (4:ℝ)^j * (ε + max (l-1) 0) ≤ 1)
    (hs : h < j → 1/2 ≤ (2:ℝ)^h * z) :
    ScaleData.Shell j h u l ε (C^2/2) ∧ (h < j → 1/8 ≤ (4:ℝ)^h*(1-u)) := by
  have heq : ((2:ℝ)^h * z)^2 = 2 * ((4:ℝ)^h*(1-u)) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num, hd]
    ring
  refine ⟨⟨hle, hu, by nlinarith, he, hp, ?_, hc⟩, fun hj => ?_⟩
  · linarith only [heq, pow_le_pow_left₀ (by positivity) hw 2]
  · linarith only [heq, pow_le_pow_left₀ (by norm_num) (hs hj) 2]

theorem shell_count {I : Type} (L : ℕ → Finset I) (dist : ℕ → I → ℝ)
    (hle : h ≤ j) (hz : ∀ g ∈ L j, dist j g ≤ 2)
    (hc : ∀ R : ℝ, 1 / (2:ℝ)^j ≤ R →
      (((L j).filter fun g => dist j g ≤ R).card : ℝ) ≤ C * (R / (1 / (2:ℝ)^j))^d) :
    ((shells L (fun i g => shell i (dist i g)) j h).card : ℝ) ≤
      C * 2^d * exp (d * (shellScale j - shellScale h)) := by
  rw [← shell_cost]
  refine le_trans ?_ (hc _ (shell_radius hle))
  apply Nat.cast_le.mpr
  apply card_le_card
  intro g hg
  obtain ⟨hmem, hs⟩ := mem_filter.mp hg
  refine mem_filter.mpr ⟨hmem, ?_⟩
  have hw := shell_width j (hz g hmem)
  change shell j (dist j g) = h at hs
  rw [hs] at hw
  rwa [le_div_iff₀ (by positivity), mul_comm]

theorem cover_choice {I : Type} (L : ℕ → Finset I) (dist : ℕ → I → ℝ)
    (fallback : I) {k : ℕ} (h : ∀ j ∈ Icc 1 k, ∃ g ∈ L j, dist j g ≤ C / (2:ℝ)^j) :
    ∃ best : ℕ → I, ∀ j ∈ Icc 1 k, best j ∈ L j ∧ (2:ℝ)^j * dist j (best j) ≤ C := by
  have hh : ∀ j : ℕ, ∃ g : I, j ∈ Icc 1 k → g ∈ L j ∧ (2:ℝ)^j * dist j g ≤ C := by
    intro j
    by_cases hj : j ∈ Icc 1 k
    · obtain ⟨g, hg, hu⟩ := h j hj
      exact ⟨g, fun _ => ⟨hg, by rwa [mul_comm, ← le_div_iff₀ (by positivity)]⟩⟩
    · exact ⟨fallback, fun hx => (hj hx).elim⟩
  exact ⟨fun j => (hh j).choose, fun j => (hh j).choose_spec⟩

end GraphClustering.MatrixSearch.General
end
