module

public import BrownianSurviveScalar

/-! Stop the signed gap to the decreasing boundary by setting it to zero
after the first strict crossing. The discarded gap at the crossing is
nonpositive. -/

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


def depth (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b a : ℝ) (i : ℕ) : Ω → ℝ :=
  (below W v b (-a) i).indicator fun ω => boundary b (-a) i - W (v i) ω

theorem depth_zero (h : IsPreBrownianReal W P) (hv : Grid v l c C) (b a : ℝ) :
    depth W v b a 0 =ᵐ[P] fun _ => b := by
  filter_upwards [h.eval_zero_ae_eq_zero] with ω hω
  simp [depth,below_zero,boundary,hv.zero,hω,root_zero]

theorem depth_mem (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (b a : ℝ) (i : ℕ) :
    MemLp (depth W v b a i) 2 P := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  exact ((memLp_const _).sub ((h.hasLaw_eval _).memLp (memLp_id_gaussianReal' _ (by simp)))).indicator
    (below_meas h v b (-a) i)

omit [MeasurableSpace Ω] in
theorem depth_lower (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b a : ℝ) (i : ℕ) (ω : Ω) :
    depth W v b a i ω -
      (below W v b (-a) i).indicator (fun _ => a * (root (i+1) - root i)) ω -
      (below W v b (-a) i).indicator (W (v (i+1)) - W (v i)) ω ≤
      depth W v b a (i+1) ω := by
  unfold depth
  by_cases hω : ω ∈ below W v b (-a) i
  · rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.sub_apply]
    by_cases hn : ω ∈ below W v b (-a) (i+1)
    · rw [Set.indicator_of_mem hn]
      unfold boundary
      exact le_of_eq (by ring)
    · rw [Set.indicator_of_notMem hn]
      have hg : boundary b (-a) (i+1) ≤ W (v (i+1)) ω := by
        by_contra! h'
        apply hn
        intro j hj
        rcases (mem_Icc.mp hj).2.eq_or_lt with rfl | hj'
        · exact h'.le
        · exact hω _ (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,Nat.le_of_lt_succ hj'⟩)
      unfold boundary at hg ⊢
      linarith only [hg]
  · have hn : ω ∉ below W v b (-a) (i+1) := fun h => hω (below_mono (Nat.le_succ i) h)
    simp [hω,hn]

theorem mean_step (h : IsPreBrownianReal W P) (hv : Grid v l c C) (b a : ℝ) (hi : i < l) :
    (∫ ω, depth W v b a i ω ∂P) - (∫ ω, depth W v b a (i+1) ω ∂P) ≤
      a * (root (i+1)-root i) * P.real (below W v b (-a) i) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  have hm := below_meas h v b (-a) i
  have hi' (j : ℕ) := (depth_mem h v b a j).integrable (by norm_num)
  have hb := (integrable_const (a * (root (i+1) - root i))).indicator₀ hm
  have hz := (normal_integrable (h.hasLaw_sub (v (i+1)) (v i))).indicator₀ hm
  have ht := integral_mono (((hi' i).sub hb).sub hz) (hi' (i+1)) (depth_lower W v b a i)
  rw [integral_sub' ((hi' i).sub hb) hz,integral_sub' (hi' i) hb,
    hv.indicator_centered h (Nat.le_succ i) hi b (-a),integral_indicator₀ hm,
    setIntegral_const,smul_eq_mul] at ht
  linarith only [ht]

omit [MeasurableSpace Ω] in
theorem depth_upper (ha : 0 < a) (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b : ℝ) (i : ℕ) (ω : Ω) :
    depth W v b a (i+1) ω ^ 2 ≤ depth W v b a i ω ^ 2 -
      2 * (depth W v b a i * (W (v (i+1)) - W (v i))) ω +
      (below W v b (-a) i).indicator (fun x => ((W (v (i+1)) - W (v i)) x)^2) ω := by
  rw [Pi.mul_apply]
  unfold depth
  by_cases hω : ω ∈ below W v b (-a) i
  · simp only [Set.indicator_of_mem hω, Pi.sub_apply]
    have he : (boundary b (-a) i - W (v i) ω)^2 -
        2 * ((boundary b (-a) i - W (v i) ω) * (W (v (i+1)) ω - W (v i) ω)) +
        (W (v (i+1)) ω - W (v i) ω)^2 = (boundary b (-a) i - W (v (i+1)) ω)^2 := by ring
    rw [he]
    by_cases hn : ω ∈ below W v b (-a) (i+1)
    · rw [Set.indicator_of_mem hn]
      apply pow_le_pow_left₀ (sub_nonneg.mpr (hn (i+1) (mem_Icc.mpr ⟨by omega,le_rfl⟩)))
      exact sub_le_sub (add_le_add le_rfl
        (mul_le_mul_of_nonpos_left (root_mono (Nat.le_succ i)) (neg_nonpos.mpr ha.le))) le_rfl
    · rw [Set.indicator_of_notMem hn]
      simpa using sq_nonneg (boundary b (-a) i - W (v (i+1)) ω)
  · have hn : ω ∉ below W v b (-a) (i+1) := fun h => hω (below_mono (Nat.le_succ i) h)
    simp [hω,hn]

theorem depth_cs (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (b a : ℝ) (n : ℕ) (r : ℝ) :
    2 * r * (∫ ω, depth W v b a n ω ∂P) ≤
      r^2 * P.real (below W v b (-a) n) + (∫ ω, depth W v b a n ω^2 ∂P) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  have hm := below_meas h v b (-a) n
  have hd := depth_mem h v b a n
  have hl := (hd.integrable (by norm_num)).const_mul (2*r)
  have hr := (integrable_const (r^2)).indicator₀ hm
  have ht := integral_mono hl (hr.add hd.integrable_sq) (by
    intro ω
    simp only [Pi.add_apply,depth]
    by_cases hω : ω ∈ below W v b (-a) n
    · rw [Set.indicator_of_mem hω,Set.indicator_of_mem hω]
      linarith only [sq_nonneg (r - (boundary b (-a) n - W (v n) ω))]
    · simp [hω])
  rw [integral_const_mul,integral_add' hr hd.integrable_sq,integral_indicator₀ hm,
    setIntegral_const,smul_eq_mul,mul_comm (P.real _)] at ht
  exact ht

end GraphClustering.BrownianSurvive
end
