module
public import CycleScaleCritical

/-! Translate actual distances of unit profiles and the two cutoff
conditions into the hypotheses of the scalar comparisons. -/

@[expose] public section
noncomputable section
open Real Filter Topology
open scoped RealInnerProductSpace
namespace GraphClustering.Cycle.ScaleData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f g : E} {j h : ℕ} {l ε C : ℝ}

theorem shell_of_profiles (hf : ‖f‖ = 1) (hg : ‖g‖ = 1) (hle : h ≤ j)
    (hu : 0 ≤ ⟪f,g⟫) (he : 0 ≤ ε) (hp : ε ≤ l * ⟪f,g⟫)
    (hw : (2:ℝ)^h * ‖f-g‖ ≤ C)
    (hc : (4:ℝ)^j * (ε + max (l-1) 0) ≤ 1)
    (hs : h < j → 1/2 ≤ (2:ℝ)^h * ‖f-g‖) :
    Shell j h ⟪f,g⟫ l ε (C^2/2) ∧ (h < j → 1/8 ≤ (4:ℝ)^h*(1-⟪f,g⟫)) := by
  have hu1 := (le_abs_self _).trans (abs_real_inner_le_norm f g)
  rw [hf,hg,mul_one] at hu1
  have heq : ((2:ℝ)^h * ‖f-g‖)^2 = 2 * ((4:ℝ)^h*(1-⟪f,g⟫)) := by
    rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, show (2:ℝ)^2 = 4 by norm_num,
      norm_sub_sq_real,hf,hg]
    ring
  refine ⟨⟨hle, hu, hu1, he, hp, ?_, hc⟩,fun hj => ?_⟩
  · linarith only [heq, pow_le_pow_left₀ (by positivity) hw 2]
  · linarith only [heq, pow_le_pow_left₀ (by norm_num) (hs hj) 2]

/-- The slack in the horizon makes the below-boundary correction
negligible even for sequences approaching the boundary arbitrarily slowly. -/
theorem deficit_decay {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => (4:ℝ)^(boundaryHorizon (T n)) * exp (-2*T n)) atTop (𝓝 0) := by
  have hg := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hT
  have he := tendsto_exp_atBot.comp
    (hg.const_mul_atTop_of_neg (by norm_num : (-2:ℝ) < 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hT.eventually (eventually_ge_atTop 1)] with n hn
  have hp := Real.rpow_le_self_of_one_le hn (by norm_num : (1 / 4 : ℝ) ≤ 1)
  have hl := log_pos (by norm_num : (1:ℝ) < 2)
  have hj : boundaryHorizon (T n) * log 2 ≤ T n - T n ^ (1/4 : ℝ) :=
    (le_div_iff₀ hl).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hp) hl.le))
  have hpow : (4:ℝ)^boundaryHorizon (T n) =
      exp (boundaryHorizon (T n) * (2 * log 2)) := by
    rw [show (2:ℝ)*log 2 = log 4 by
      rw [show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat],
      exp_natCast_mul,exp_log (by norm_num)]
  simp only [Function.comp_apply]
  rw [hpow,← exp_add,exp_le_exp]
  linarith only [hj]

theorem cutoff_tests {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hC : 0 ≤ C) :
    ∀ᶠ n : ℕ in atTop, ∀ (j : ℕ) (ε l : ℝ), j ≤ searchHorizon n → 0 ≤ ε →
      ε + max (l-1) 0 ≤ C * (n:ℝ)^(-(1:ℝ)/3) * log n →
      1-l ≤ exp (-2*T n) →
      (4:ℝ)^j*(ε + max (l-1) 0) ≤ 1 ∧
      (j ≤ boundaryHorizon (T n) → (4:ℝ)^j * (ε + |1-l|) ≤ 1) := by
  have ht := searchError_decay.const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    (deficit_decay hT).eventually_le_const (by norm_num : (0:ℝ) < 1/2),
    tendsto_natCast_atTop_atTop.eventually (tendsto_log_atTop.eventually
      (eventually_ge_atTop 1))] with n hv hd hn
  intro j ε l hj he hu hl
  have hnon : 0 ≤ ε + max (l-1) 0 := add_nonneg he (le_max_right _ _)
  have hh : (4:ℝ)^j*(ε + max (l-1) 0) ≤ 1/2 := by
    have hz : 0 ≤ log n := zero_le_one.trans hn
    apply le_trans _ hv
    simp only [searchError,cycleError,Nat.cast_pow,Nat.cast_ofNat]
    calc
      _ ≤ (4:ℝ)^searchHorizon n * (C * (n:ℝ)^(-(1:ℝ)/3) * log n) :=
        mul_le_mul (pow_le_pow_right₀ (by norm_num) hj) hu hnon (by positivity)
      _ ≤ (4:ℝ)^searchHorizon n * (C * (n:ℝ)^(-(1:ℝ)/3) * (log n)^7) := by
        have hp : log n ≤ (log n)^7 := by simpa using pow_le_pow_right₀ hn (by decide : 1 ≤ 7)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (by positivity)
      _ = _ := by ring
  refine ⟨by linarith only [hh],fun hj' => ?_⟩
  have hs : |1-l| ≤ max (l-1) 0 + exp (-2*T n) := by
    rw [abs_le]
    constructor <;> linarith only [hl,le_max_left (l-1) 0,le_max_right (l-1) 0,exp_pos (-2*T n)]
  have hδ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj')
    (exp_pos (-2*T n)).le
  linarith only [hd,hδ,hh,mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (4:ℝ)^j)]

end GraphClustering.Cycle.ScaleData
end
