module

public import ReplicateScales

/-! Dyadic trial scale and linear attenuation grid in Lemma 14. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.TrialSearch

variable {ℓ n : ℕ} {Λ r l c₂ C c : ℝ}

abbrev rho (n : ℕ) : ℝ := Replicate.rho n

/-- The attenuation grid runs from 1/(2Λ) through 1. -/
def level (Λ : ℝ) {n : ℕ} (i : Fin (n+1)) : ℝ :=
  1/(2*Λ) + (1-1/(2*Λ))*(i:ℝ)/n

theorem level_bounds (hΛ : 1 ≤ Λ) (i : Fin (n+1)) :
    1/(2*Λ) ≤ level Λ i ∧ level Λ i ≤ 1 := by
  have hp := zero_lt_one.trans_le hΛ
  have h₀ : 0 ≤ 1-1/(2*Λ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  unfold level
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [add_comm,← le_sub_iff_add_le]
  by_cases hn : n = 0
  · simpa only [hn,Nat.cast_zero,div_zero] using h₀
  rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_of_lt_succ i.isLt) h₀

theorem level_mono (hΛ : 1 ≤ Λ) (i j : Fin (n+1)) (h : i ≤ j) : level Λ i ≤ level Λ j := by
  have hp := zero_lt_one.trans_le hΛ
  have h₀ : 0 ≤ 1-1/(2*Λ) := sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith))
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) h₀) (Nat.cast_nonneg _))

theorem level_last (Λ : ℝ) (hn : 0 < n) : level Λ (Fin.last n) = 1 := by
  rw [level,Fin.val_last,mul_div_cancel_right₀ _ (by positivity : (n:ℝ) ≠ 0)]
  ring

theorem level_zero (Λ : ℝ) (n : ℕ) : level Λ (0 : Fin (n+1)) = 1/(2*Λ) := by
  simp [level]

theorem crossing (hΛ : 1 ≤ Λ) (hn : 0 < n) (hr : 0 < r)
    (hmesh : 100*Λ ≤ n*r) (hl : 1+1.01*r ≤ l) (hu : l ≤ Λ) :
    ∃ i : Fin (n+1), 1+r ≤ level Λ i*l ∧ level Λ i*l ≤ 1+1.01*r ∧
      ∀ j < i, level Λ j*l < 1+r := by
  let S := (univ : Finset (Fin (n+1))).filter (fun i => 1+r ≤ level Λ i*l)
  have hS : S.Nonempty := ⟨Fin.last n,mem_filter.mpr
    ⟨mem_univ _,by rw [level_last Λ hn]; linarith⟩⟩
  let i := S.min' hS
  have hi : 1+r ≤ level Λ i*l := (mem_filter.mp (S.min'_mem hS)).2
  have hmin (j : Fin (n+1)) (hj : j < i) : level Λ j*l < 1+r :=
    lt_of_not_ge fun h => hj.not_ge (S.min'_le j (mem_filter.mpr ⟨mem_univ _,h⟩))
  refine ⟨i,hi,?_,hmin⟩
  have hp := zero_lt_one.trans_le hΛ
  have hi' : i ≠ 0 := by
    intro he
    rw [he,level_zero,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at hi
    nlinarith
  have hval : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi' (Fin.ext h))
  let j : Fin (n+1) := ⟨i.val-1,by omega⟩
  have hj : j < i := by change i.val-1 < i.val; omega
  have hd : (i:ℝ) = j+1 := by exact_mod_cast (show i.val = j.val+1 by change i.val = i.val-1+1; omega)
  have hs : level Λ i*l = level Λ j*l + (1-1/(2*Λ))*l/n := by
    rw [level,level,hd]
    ring
  have hb : (1-1/(2*Λ))*l/n ≤ 0.01*r := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    have := mul_nonneg (show 0 ≤ 1/(2*Λ) by positivity) (show 0 ≤ l by linarith)
    linarith only [this,hu,hmesh]
  linarith only [hs,hb,hmin j hj]

/-- Use the floor of the binary logarithm, so testing a proposed dyadic
scale only requires cubing it and comparing with a fixed multiple. -/
def budget (c₂ : ℝ) (n : ℕ) : ℝ :=
  (c₂/2)^3 * (log 2 * (Nat.log 2 n : ℝ))

def exponents (c₂ : ℝ) (n : ℕ) :=
  insert n ((range n).filter (fun k => (n:ℝ) * Replicate.spacing k ^ 3 ≤ budget c₂ n))

theorem exponents_nonempty (c₂ : ℝ) (n : ℕ) : (exponents c₂ n).Nonempty :=
  ⟨n,mem_insert_self _ _⟩

def power (c₂ : ℝ) (n : ℕ) : ℕ := (exponents c₂ n).min' (exponents_nonempty c₂ n)

def dyadic (c₂ : ℝ) (n : ℕ) : ℝ := Replicate.spacing (power c₂ n)

theorem power_le (c₂ : ℝ) (n : ℕ) : power c₂ n ≤ n :=
  min'_le _ _ (mem_insert_self _ _)

theorem dyadic_pos (c₂ : ℝ) (n : ℕ) : 0 < dyadic c₂ n := Replicate.spacing_pos _

theorem dyadic_le_one (c₂ : ℝ) (n : ℕ) : dyadic c₂ n ≤ 1 := Replicate.spacing_le _

theorem budget_bounds (hn : 2 ≤ n) (hc₂ : 0 ≤ c₂) :
    (c₂/2)^3 * log n / 2 ≤ budget c₂ n ∧ budget c₂ n ≤ (c₂/2)^3 * log n := by
  have hp : 0 < n := by omega
  have hlog := log_pos (by norm_num : (1:ℝ) < 2)
  have hu := Real.log_le_log (by positivity : 0 < (2:ℝ)^(Nat.log 2 n))
    (show (2:ℝ)^(Nat.log 2 n) ≤ n by exact_mod_cast Nat.pow_log_le_self 2 hp.ne')
  have hl := Real.log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ (2:ℝ)^(Nat.log 2 n).succ by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le)
  rw [log_pow] at hu hl
  rw [Nat.cast_succ] at hl
  have hi : (1:ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  unfold budget
  rw [mul_div_assoc]
  constructor
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hl,mul_le_mul_of_nonneg_right hi hlog.le]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith only [hu]

theorem dyadic_budget (hb : 1 ≤ budget c₂ n) :
    n * dyadic c₂ n ^ 3 ≤ budget c₂ n := by
  have hm : power c₂ n ∈ exponents c₂ n := min'_mem _ _
  rcases mem_insert.mp hm with h|h
  · rw [dyadic,h]
    have h₁ : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast Nat.lt_two_pow_self.le
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (Replicate.spacing_pos n).le (Replicate.spacing_le n)
        (by decide : 3 ≠ 0)) (Nat.cast_nonneg n)) ?_
    rw [Replicate.spacing,← div_eq_mul_inv]
    exact ((div_le_one (by positivity)).mpr h₁).trans hb
  exact (mem_filter.mp h).2

theorem dyadic_maximal (hk : 0 < power c₂ n) :
    budget c₂ n < 8 * (n * dyadic c₂ n ^ 3) := by
  let k := power c₂ n - 1
  have he : power c₂ n = k+1 := by unfold k; omega
  have h₁ : k < power c₂ n := by omega
  have h₂ := h₁.trans_le (power_le c₂ n)
  have hi : k ∉ exponents c₂ n := fun h => h₁.not_ge (min'_le _ k h)
  have hh : budget c₂ n < n * Replicate.spacing k ^ 3 :=
    lt_of_not_ge fun h => hi (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr h₂,h⟩))
  refine hh.trans_eq ?_
  rw [dyadic,he,Replicate.spacing,Replicate.spacing,pow_succ (2:ℝ) k,mul_inv_rev]
  ring

/-- Cubic budget and comparison with the statistical rate. In the
manuscript's notation, the cubic budget coefficient is (c₂/2)^3. -/
theorem dyadic_bounds (hc₂ : 0 < c₂) :
    ∀ᶠ n : ℕ in atTop,
      (c₂/2)^3 * log n / 16 ≤ n * dyadic c₂ n ^ 3 ∧
      dyadic c₂ n ≤ c₂ * rho n / 2 := by
  have hb := (Replicate.log_inf.const_mul_atTop
    (by positivity : 0 < (c₂/2)^3)).atTop_div_const (by norm_num : (0:ℝ) < 2)
  filter_upwards [eventually_ge_atTop 2,hb.eventually (eventually_ge_atTop 1),
    (Replicate.test_zero (c₂/2)).eventually_lt_const zero_lt_one] with n hn hl hs
  have hp : 0 < n := by omega
  obtain ⟨hlo,hhi⟩ := budget_bounds hn hc₂.le
  have h := (dyadic_budget (hl.trans hlo)).trans hhi
  have hu : dyadic c₂ n ≤ Replicate.testScale (c₂/2) n := by
    refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) ?_
      (le_of_mul_le_mul_left (a := (n:ℝ)) ?_ (by positivity))
    · have h₀ := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hp)
      unfold Replicate.testScale Replicate.rho Path.scale
      positivity
    rwa [Replicate.test_cube hp]
  have hk : 0 < power c₂ n := by
    apply Nat.pos_of_ne_zero
    intro he
    have h' := hu.trans_lt hs
    simp [dyadic,he,Replicate.spacing] at h'
  refine ⟨?_,hu.trans_eq (by unfold Replicate.testScale; ring)⟩
  linarith only [hlo,dyadic_maximal hk]

theorem dyadic_zero (hc₂ : 0 < c₂) : Tendsto (dyadic c₂) atTop (𝓝 0) := by
  have hh := (Replicate.rho_zero.const_mul c₂).div_const 2
  simp only [mul_zero,zero_div] at hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun n => (dyadic_pos c₂ n).le) ((dyadic_bounds hc₂).mono fun _ h => h.2)

theorem dyadic_growth (hc₂ : 0 < c₂) :
    Tendsto (fun n : ℕ => n * dyadic c₂ n ^ 3) atTop atTop := by
  have hb := (Replicate.log_inf.const_mul_atTop
    (by positivity : 0 < (c₂/2)^3)).atTop_div_const (by norm_num : (0:ℝ) < 16)
  exact tendsto_atTop_mono' _ ((dyadic_bounds hc₂).mono fun _ h => h.1) hb

end GraphClustering.TrialSearch
end
