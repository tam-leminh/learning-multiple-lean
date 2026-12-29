module

public import ReplicateEstimates
public import CycleScaleGeometry

/-! The transition scale, the testing scale and the effective time in Proposition 29. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l A C D c₀ : ℝ} {levels : ℕ → ℝ}

def rho (n : ℕ) := (log n)^(1/3:ℝ) * Path.scale n

def testScale (A : ℝ) (n : ℕ) := A*rho n

def floorGap (l : ℝ) (n : ℕ) := max (max (1-l) 0) (Path.scale n)

def clock (l : ℝ) (n : ℕ) := log (1/floorGap l n)/2

def last (l : ℝ) (n : ℕ) := boundaryHorizon (clock l n)

def excess (l c₀ : ℝ) := if 1 < l then c₀^(1/3:ℝ) else 0

def Critical (levels : ℕ → ℝ) (c₀ : ℝ) :=
  Tendsto levels atTop (𝓝 1) ∧ ∀ᶠ n : ℕ in atTop, (n:ℝ)*(max (levels n-1) 0)^3 ≤ c₀*log n

theorem scale_pos (hn : 0 < n) : 0 < Path.scale n := by unfold Path.scale; positivity

theorem rho_eq (hn : 1 ≤ n) : rho n = (log n/n)^(1/3:ℝ) := by
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [rho,Path.scale,Real.div_rpow hl (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv _ ((n:ℝ)^(1/3:ℝ))]

theorem cube_root {x : ℝ} (hx : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_mul_natCast hx]
  norm_num

theorem rho_cube (hn : 1 ≤ n) : n * rho n ^ 3 = log n := by
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [rho_eq hn,cube_root (by positivity),mul_div_cancel₀ _ (by positivity)]

theorem scale_cube (hn : 0 < n) : n * Path.scale n ^ 3 = 1 := by
  rw [Path.scale,Real.rpow_neg (by positivity),inv_pow,cube_root (by positivity),
    mul_inv_cancel₀ (by positivity)]

theorem test_cube (hn : 1 ≤ n) (A : ℝ) : n * testScale A n ^ 3 = A^3 * log n := by
  rw [testScale,mul_pow,mul_left_comm,rho_cube hn]

theorem log_inf : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_scale (s d : ℝ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => (log n)^s * (n:ℝ)^(-d)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s d hd).comp log_inf).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp only [Function.comp_apply,Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)),mul_comm]

theorem scale_zero : Tendsto Path.scale atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_natCast_atTop_atTop

theorem rho_zero : Tendsto rho atTop (𝓝 0) :=
  log_scale (1/3) (1/3) (by norm_num)

theorem test_zero (A : ℝ) : Tendsto (testScale A) atTop (𝓝 0) := by
  have h := rho_zero.const_mul A
  rw [mul_zero] at h
  exact h

theorem sqrt_test_zero (A : ℝ) :
    Tendsto (fun n : ℕ => √n * testScale A n ^ 2) atTop (𝓝 0) := by
  have h := (log_scale (2/3) (1/6) (by norm_num)).const_mul (A^2)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  rw [testScale,rho,Path.scale,mul_pow,mul_pow,Real.sqrt_eq_rpow,
    ← Real.rpow_mul_natCast hl,← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ n)]
  push_cast
  rw [show (1/3:ℝ)*2 = 2/3 by norm_num,show -(1/6:ℝ) = 1/2 + -(1/3:ℝ)*2 by norm_num,
    Real.rpow_add (by positivity : (0:ℝ) < n)]
  ring

theorem floor_pos (l : ℝ) (hn : 0 < n) : 0 < floorGap l n :=
  lt_of_lt_of_le (scale_pos hn) (le_max_right _ _)

theorem floor_zero (hl : Tendsto levels atTop (𝓝 1)) :
    Tendsto (fun n => floorGap (levels n) n) atTop (𝓝 0) := by
  have h := ((tendsto_const_nhds.sub hl).max tendsto_const_nhds).max scale_zero
    (a₁ := max ((1:ℝ)-1) 0)
  simpa only [floorGap,sub_self,max_self] using h

theorem clock_inf (hl : Tendsto levels atTop (𝓝 1)) :
    Tendsto (fun n => clock (levels n) n) atTop atTop := by
  have hs : Tendsto (fun n => floorGap (levels n) n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨floor_zero hl,
      (eventually_gt_atTop 0).mono (fun _ hn => floor_pos _ hn)⟩
  have h := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hs)
  simpa only [clock,one_div,Real.log_inv,Function.comp_def] using
    h.atTop_div_const (by norm_num : (0:ℝ) < 2)

theorem clock_id (hn : 0 < n) (l : ℝ) : exp (-2*clock l n) = floorGap l n := by
  rw [clock,one_div,Real.log_inv,show -2*(-log (floorGap l n)/2) = log (floorGap l n) by ring,
    Real.exp_log (floor_pos _ hn)]

theorem clock_bound (hn : 0 < n) (l : ℝ) : clock l n ≤ log n / 6 := by
  have hh := Real.log_le_log (scale_pos hn)
    (show Path.scale n ≤ floorGap l n from le_max_right _ _)
  rw [Path.scale,Real.log_rpow (by positivity)] at hh
  rw [clock,one_div,Real.log_inv]
  linarith

theorem clock_fine (hn : 0 < n) (hl : 1-l ≤ Path.scale n) : clock l n = log n / 6 := by
  have he : floorGap l n = Path.scale n :=
    max_eq_right (max_le hl (scale_pos hn).le)
  rw [clock,one_div,Real.log_inv,he,Path.scale,Real.log_rpow (by positivity)]
  ring

theorem scale_le_rho (hl : 1 ≤ log n) : Path.scale n ≤ rho n := by
  have hp : 0 ≤ Path.scale n := by unfold Path.scale; positivity
  exact le_mul_of_one_le_left hp (Real.one_le_rpow hl (by norm_num))

theorem rho_le (hl : 1 ≤ log n) : rho n ≤ log n * Path.scale n := by
  unfold rho
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hl (by norm_num))
    (by unfold Path.scale; positivity)

theorem scale_floor (hn : 0 < n) : (√n)⁻¹ ≤ Path.scale n := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg (by positivity),Path.scale]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)

theorem scale_upper (hn : 0 < n) : Path.scale n ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)

theorem test_lower (hA : 1 ≤ A) (hl : 1 ≤ log n) : Path.scale n ≤ testScale A n :=
  (scale_le_rho hl).trans (le_mul_of_one_le_left
    (by have := zero_le_one.trans hl; unfold rho Path.scale; positivity) hA)

theorem test_size (hn : 1 ≤ n) (hA : 1 ≤ A) (hl : 1 ≤ log n) : 1 ≤ n * testScale A n := by
  have hs := scale_upper hn
  rw [← scale_cube hn]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_of_le_one (scale_pos hn).le hs (by decide : 3 ≠ 0)).trans (test_lower hA hl))
    (Nat.cast_nonneg _)

theorem excess_range (hl : 0 < c₀) (hu : c₀ ≤ 1) : excess l c₀ ∈ Set.Icc (0:ℝ) 1 := by
  unfold excess
  split
  · exact ⟨by positivity,Real.rpow_le_one hl.le hu (by norm_num)⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem supercritical (hn : 1 ≤ n) (hl : 0 < c₀)
    (h : (n:ℝ)*(max (l-1) 0)^3 ≤ c₀*log n) :
    max (l-1) 0 ≤ excess l c₀ * rho n := by
  have h0 := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  unfold excess
  split
  · have hρ : 0 ≤ rho n := by unfold rho Path.scale; positivity
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow,cube_root hl.le,rho_eq hn,cube_root (by positivity)]
    rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
    exact h
  · rename_i hh
    simp [max_eq_right (by linarith : l-1 ≤ 0)]


end GraphClustering.Replicate
end
