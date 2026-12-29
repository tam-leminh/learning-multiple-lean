module

public import GraphRiskClip
public import Lemma12First

/-! Squared risk and fixed-tolerance error for the observed, clipped boundary search. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.GraphSample

open Inference LocalLaw

variable {ℓ m n p : ℕ} {F : Classes ℓ} {g : Cube.Given}
variable {b l t c C : ℝ}
variable [NeZero ℓ] [NeZero m]

def upperConstant (C : ℝ) := 4*C^2 * (4*C*√6 + 1 + C)

theorem rate_arithmetic (hC : 1 ≤ C) :
    ∀ᶠ n : ℕ in atTop, 0 < log (n:ℝ) ∧
      4*C^2 * (4*C / √(log n/6) + √(log n/n)^2 + C/n) ≤ upperConstant C / √(log n) := by
  have hlim : Tendsto (fun n : ℕ => log (n:ℝ)^2 / n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
        tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually_le_const zero_lt_one,eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 1)] with n hn hN hL
  change 1 ≤ log (n:ℝ) at hL
  have hp : (0:ℝ) < n := by positivity
  have hpos := zero_lt_one.trans_le hL
  have hs : 0 < √(log n) := Real.sqrt_pos.mpr hpos
  have hs' : √(log n) ≤ log n := sqrt_le_iff.mpr ⟨hpos.le, by nlinarith⟩
  have h2 : log (n:ℝ) ^ 2 ≤ n := by simpa using (div_le_iff₀ hp).mp hn
  have hs'' : √(log n) ≤ n := by nlinarith
  have hl : log (n:ℝ) / n ≤ 1 / √(log n) := by
    rw [div_le_div_iff₀ hp hs]
    nlinarith
  refine ⟨hpos,?_⟩
  rw [upperConstant,mul_div_assoc (4*C^2),add_div,add_div,sq_sqrt (by positivity),
    sqrt_div hpos.le,div_div_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hl _)
    (div_le_div_of_nonneg_left (zero_le_one.trans hC) hs hs'')) (by positivity)

omit [NeZero m] in
theorem estimator_mse_bound {f : Rule m} {u : ShortSearch.Report f}
    (hu : ∀ a n p, @Measurable _ _ _ (borel Path.Space) (u a n p))
    (hf : ∀ a n p w, |(f a n p).output w| ≤ 1) (hr : ShortSearch.Rate F g f u b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b → ∀ P ∈ F.atLevel 1,
      squaredLoss (law P m n p) (f (CandidateNet.supplied g P) n p) P.covariance ≤
        ENNReal.ofReal (C / √(log n)) := by
  obtain ⟨C,hC,h⟩ := hr
  have hC' : 0 < C := zero_lt_one.trans_le hC
  refine ⟨upperConstant C,by unfold upperConstant; positivity,?_⟩
  filter_upwards [h,rate_arithmetic hC,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hn hrate hN
  intro p hs P hP
  let a := CandidateNet.supplied g P
  let e := f a n p
  let δ := fun w => ‖u a n p w - GraphInputs.image P.η P.triple‖
  have hm : Measurable δ := by
    let _ := borel Path.Space
    have _ : BorelSpace Path.Space := ⟨rfl⟩
    have hcont : Continuous (fun z => ‖z - GraphInputs.image P.η P.triple‖) :=
      (continuous_id.sub continuous_const).norm
    exact hcont.measurable.comp (hu a n p)
  have := original_prob P p F.positive (F.box P.η hP.1) hN
  have := graph_prob P m n p
  obtain ⟨hbad,htail⟩ := hn p hs P hP
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hrate.2)
  have hlog := hrate.1
  exact clipped_integral (law P m n p ⊗ₘ e.random) hm (fun _ => norm_nonneg _)
    e.measurable (ShortSearch.covariance_le P) (hf a n p) hC (by positivity)
    (by positivity) hbad htail

theorem mse_upper (F : Classes ℓ) (g : Cube.Given)
    (hm : m = 2 * Cube.dimension ℓ g) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
      mse F g m n p 1 ≤ ENNReal.ofReal (C / √(log n)) := by
  obtain ⟨f,u,hu,hf,h⟩ := lemma12_first F g hm
  obtain ⟨C,hC,hq⟩ := estimator_mse_bound hu hf (h b hb)
  refine ⟨C,hC,?_⟩
  filter_upwards [hq] with n hn p hp
  refine iInf_le_of_le (fun a => f a n p) ?_
  exact iSup_le fun P => iSup_le fun hP => hn p hp P hP

theorem tail_upper (F : Classes ℓ) (g : Cube.Given)
    (hm : m = 2 * Cube.dimension ℓ g) (hb : 1 ≤ b) (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
      tail F g m n p 1 t ≤ ENNReal.ofReal (C / √(log n)) := by
  obtain ⟨C,hC,h⟩ := mse_upper F g hm hb
  refine ⟨C / t^2,by positivity,?_⟩
  filter_upwards [h] with n hn p hp
  exact tail_le_of_mse_le ht (hn p hp)

end GraphClustering.GraphSample
end
