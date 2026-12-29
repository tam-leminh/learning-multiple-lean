module

public import GraphRiskComparison

/-! Dyadic integration of a logarithmic profile tail, uniform in the probability space. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.GraphSample

open Inference LocalLaw

variable {Ω : Type} [MeasurableSpace Ω] {δ : Ω → ℝ} {C q : ℝ}

def shell (k : ℕ) : ℝ := (1/2 : ℝ) ^ k

theorem shell_pos (k : ℕ) : 0 < shell k := by unfold shell; positivity

theorem shell_le (k : ℕ) : shell k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

theorem shell_succ (k : ℕ) : shell (k+1) = shell k / 2 := by
  rw [shell,pow_succ,shell]
  ring

theorem approx_shell {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    ∃ k : ℕ, shell (k+1) < x ∧ x ≤ shell k := by
  have h : ∃ j : ℕ, shell j < x := exists_pow_lt_of_lt_one hx (by norm_num)
  have hn := Nat.find_spec h
  cases he : Nat.find h with
  | zero =>
    rw [he,shell,pow_zero] at hn
    exact (hx'.not_gt hn).elim
  | succ k =>
    refine ⟨k,he ▸ hn,?_⟩
    exact le_of_not_gt (Nat.find_min h (by omega))

def cost (δ : Ω → ℝ) (k : ℕ) : Ω → ℝ≥0∞ :=
  {w | shell (k+1) < δ w}.indicator (fun _ => ENNReal.ofReal ((shell k)^2))

omit [MeasurableSpace Ω] in
theorem profile_pointwise (δ : Ω → ℝ) (hδ : ∀ w, 0 ≤ δ w) (w : Ω) :
    ENNReal.ofReal (min (δ w) 1 ^ 2) ≤ ∑' k, cost δ k w := by
  rcases (hδ w).eq_or_lt with hw | hw
  · simp [← hw]
  obtain ⟨k,hk,hk'⟩ := approx_shell (lt_min hw zero_lt_one) (min_le_right _ _)
  refine le_trans ?_ (le_tsum _ k)
  rw [cost,Set.indicator_of_mem (show w ∈ {v | shell (k+1) < δ v} from
    hk.trans_le (min_le_left _ _))]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_min hw.le zero_le_one) hk' 2)

theorem shell_weight (hC : 0 ≤ C) (hq : 0 < q) (k : ℕ) :
    ENNReal.ofReal ((shell k)^2) * ENNReal.ofReal (C * (1 + log (1 / shell (k+1))) / q) ≤
      ENNReal.ofReal (2*C / q) * (2⁻¹ : ℝ≥0∞)^k := by
  have hs := shell_pos k
  have hs' := shell_pos (k+1)
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 / shell (k+1) by positivity)
  have hw : (2⁻¹ : ℝ≥0∞)^k = ENNReal.ofReal (shell k) := by
    rw [shell,ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 1/2)]
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hw,← ENNReal.ofReal_mul (sq_nonneg _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (shell k)^2 * (C * (1 / shell (k+1)) / q) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) hC) hq.le) (sq_nonneg _)
    _ = _ := by rw [shell_succ]; field_simp

theorem shell_probability (μ : Measure Ω) (hδ : Measurable δ) (hC : 0 ≤ C) (hq : 0 < q)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {w | r < δ w} ≤ ENNReal.ofReal (C * (1 + log (1/r)) / q)) (k : ℕ) :
    ∫⁻ w, cost δ k w ∂μ ≤ ENNReal.ofReal (2*C / q) * (2⁻¹ : ℝ≥0∞)^k := by
  have hs : MeasurableSet {w | shell (k+1) < δ w} := measurableSet_lt measurable_const hδ
  unfold cost
  rw [lintegral_indicator hs,setLIntegral_const]
  exact (mul_le_mul_of_nonneg_left (h _ (shell_pos _) (shell_le _)) bot_le).trans
    (shell_weight hC hq k)

theorem integrated_tail (μ : Measure Ω) (hδ : Measurable δ) (hn : ∀ w, 0 ≤ δ w)
    (hC : 0 ≤ C) (hq : 0 < q)
    (h : ∀ r : ℝ, 0 < r → r ≤ 1 →
      μ {w | r < δ w} ≤ ENNReal.ofReal (C * (1 + log (1/r)) / q)) :
    ∫⁻ w, ENNReal.ofReal (min (δ w) 1 ^ 2) ∂μ ≤ ENNReal.ofReal (4*C / q) := by
  have hm (k : ℕ) : AEMeasurable (cost δ k) μ :=
    (measurable_const.indicator (measurableSet_lt measurable_const hδ)).aemeasurable
  refine (lintegral_mono (μ := μ) (profile_pointwise δ hn)).trans ?_
  rw [lintegral_tsum hm]
  refine (tsum_le_tsum (show (fun k => ∫⁻ w, cost δ k w ∂μ) ≤
    (fun k => ENNReal.ofReal (2*C/q) * (2⁻¹ : ℝ≥0∞)^k) from
      shell_probability μ hδ hC hq h)).trans ?_
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  rw [show 4*C/q = (2*C/q)*2 by ring, ENNReal.ofReal_mul (by positivity)]
  norm_num

end GraphClustering.GraphSample
end
