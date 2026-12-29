module

public import BrownianSurviveDepth

/-! The second moment of the surviving gap grows by at most the
one-step variance multiplied by the probability of reaching that step. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.BrownianSurvive

open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical ProbabilityTheory
open BrownianBelow

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {v : ℕ → ℝ≥0} {i j k l n : ℕ} {b a c C : ℝ}


theorem depth_centered (h : IsPreBrownianReal W P) (hv : Grid v l c C)
    (b a : ℝ) (hi : i < l) :
    (∫ ω, (depth W v b a i * (W (v (i+1)) - W (v i))) ω ∂P) = 0 := by
  let f := (region i b (-a)).indicator (fun x => boundary b (-a) i - x (Fin.last i))
  have hf : Measurable f := (measurable_const.sub (measurable_pi_apply _)).indicator
    (region_meas _ _ _)
  have he : depth W v b a i = f ∘ record W v i := by
    rw [depth,below_eq]
    ext ω
    by_cases hω : record W v i ω ∈ region i b (-a) <;>
      simp [f, Set.indicator, hω]
    rfl
  have hi' : IndepFun (depth W v b a i) (W (v (i+1)) - W (v i)) P := by
    rw [he]
    exact (hv.indep h (Nat.le_succ i) hi).comp hf measurable_id
  have hZ := h.hasLaw_sub (v (i+1)) (v i)
  rw [hi'.integral_mul_eq_mul_integral (depth_mem h v b a i).aestronglyMeasurable
      hZ.aemeasurable.aestronglyMeasurable, centered hZ, mul_zero]

theorem square_variance (h : IsPreBrownianReal W P) (hv : Grid v l c C)
    (b a : ℝ) (hi : i < l) :
    (∫ ω, (below W v b (-a) i).indicator (fun x => ((W (v (i+1)) - W (v i)) x)^2) ω ∂P) ≤
      C * P.real (below W v b (-a) i) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  let f := (region i b (-a)).indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator (region_meas _ _ _)
  have hpow : Measurable (fun x : ℝ => x^2) := by fun_prop
  let Z := W (v (i+1)) - W (v i)
  have hi' : IndepFun (f ∘ record W v i) (fun x => (Z x)^2) P :=
    (hv.indep h (Nat.le_succ i) hi).comp hf hpow
  have hZ := h.hasLaw_sub (v (i+1)) (v i)
  have he := hi'.integral_mul_eq_mul_integral
    (hf.comp_aemeasurable (record_meas h v i)).aestronglyMeasurable
    (hpow.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
  have hs : (∫ ω, (Z ω)^2 ∂P) = (variance v i (i+1):ℝ) := by
    rw [← variance_of_integral_eq_zero hZ.aemeasurable (centered hZ),hZ.variance_eq,
      variance_id_gaussianReal]
    rfl
  have hm : f ∘ record W v i = (below W v b (-a) i).indicator (fun _ => (1:ℝ)) := by
    rw [below_eq]
    ext ω
    by_cases hω : record W v i ω ∈ region i b (-a) <;> simp [f,Set.indicator,hω]
  rw [hs,hm,integral_indicator₀ (below_meas h v b (-a) i),setIntegral_const,smul_eq_mul,
    mul_one,hv.variance_eq (Nat.le_succ i) hi,mul_comm (P.real _)] at he
  refine le_trans (le_of_eq ?_) (he.le.trans (mul_le_mul_of_nonneg_right
    (hv.gap i hi).2 measureReal_nonneg))
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : ω ∈ below W v b (-a) i <;> simp [Z,hω]

theorem second_step (h : IsPreBrownianReal W P) (hv : Grid v l c C) (b : ℝ)
    (ha : 0 < a) (hi : i < l) :
    (∫ ω, depth W v b a (i+1) ω ^ 2 ∂P) - (∫ ω, depth W v b a i ω ^ 2 ∂P) ≤
      C * P.real (below W v b (-a) i) := by
  have hz : MemLp (W (v (i+1)) - W (v i)) 2 P :=
    (h.hasLaw_sub _ _).memLp (memLp_id_gaussianReal' _ (by simp))
  have hd := depth_mem h v b a i
  have hs := hz.integrable_sq.indicator₀ (below_meas h v b (-a) i)
  have hc := (hd.integrable_mul hz).const_mul (2:ℝ)
  have ht := integral_mono (depth_mem h v b a (i+1)).integrable_sq
    ((hd.integrable_sq.sub hc).add hs) (depth_upper ha W v b i)
  rw [integral_add' (hd.integrable_sq.sub hc) hs,integral_sub' hd.integrable_sq hc,
    integral_const_mul,depth_centered h hv b a hi] at ht
  linarith only [ht,square_variance h hv b a hi]

universe u

theorem falling_upper (c C : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ}
      {P : Measure Ω} {v : ℕ → ℝ≥0} {l : ℕ},
      IsPreBrownianReal W P → Grid v l c C → ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ i ≤ l,
      size i * P.real (below W v b (-a) i) ≤ K * (1+b) := by
  obtain ⟨K,hK,hrec⟩ := recursion (show 0 ≤ (1:ℝ) by norm_num)
    (sixth_nonneg C) (width_pos hc)
  refine ⟨K,hK,?_⟩
  intro Ω m W P v l h hv a b ha hb i hi
  let _ := h.isGaussianProcess.isProbabilityMeasure
  have hsub : below W v b (-a) i ⊆ below W v b 0 i := by
    intro ω hω j hj
    exact (hω j hj).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (neg_nonpos.mpr ha.le) (root_nonneg j)))
  refine (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (size_pos i).le).trans ?_
  refine hrec b i (Q W v P b 0) (D W v P b 0) hb.le (Q_nonneg _ _ _ _ _)
    (Q_zero h v b 0).le (D_zero h v b 0).le ?_
    (fun _ hn hn' => hv.Q_half h b 0 (hn.trans hi) hn')
  intro k hk
  simpa only [zero_add] using hv.D_step h hb.le (le_refl 0) (lt_of_lt_of_le hk hi)

end GraphClustering.BrownianSurvive
end
