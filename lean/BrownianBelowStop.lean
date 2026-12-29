module

public import BrownianBelowGrid

/-! A stopped gap estimate. We add a fourth root to the boundary before
measuring the gap. The cost of clipping this gap to zero on a first crossing is
then bounded by the sixth absolute moment times a summable weight. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.BrownianBelow

open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {v : ℕ → ℝ≥0} {i l : ℕ} {b A c C : ℝ}


def reserve (b A : ℝ) (i : ℕ) := boundary b A i + root i

def gap (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b A : ℝ) (i : ℕ) : Ω → ℝ :=
  (below W v b A i).indicator fun ω => reserve b A i - W (v i) ω

def D (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (P : Measure Ω) (b A : ℝ) (i : ℕ) :=
  ∫ ω, gap W v b A i ω ∂P

def Q (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (P : Measure Ω) (b A : ℝ) (i : ℕ) :=
  size i * P.real (below W v b A i)

theorem integrable_gap (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (b A : ℝ) (i : ℕ) :
    Integrable (gap W v b A i) P := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  exact ((integrable_const _).sub (normal_integrable (h.hasLaw_eval _))).indicator₀
    (below_meas h v b A i)

omit [MeasurableSpace Ω] in
theorem gap_nonneg (hi : 0 < i) (ω : Ω) : 0 ≤ gap W v b A i ω := by
  by_cases hω : ω ∈ below W v b A i
  · rw [gap, Set.indicator_of_mem hω]
    exact sub_nonneg.mpr ((hω i (mem_Icc.mpr ⟨hi,le_rfl⟩)).trans
      (le_add_of_nonneg_right (root_nonneg i)))
  · rw [gap, Set.indicator_of_notMem hω]

theorem D_zero (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (b A : ℝ) :
    D W v P b A 0 = b := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  simp only [D,gap,below_zero,Set.indicator_univ,reserve,boundary,root_zero,mul_zero,add_zero]
  rw [integral_sub (integrable_const _) (normal_integrable (h.hasLaw_eval _)),
      centered (h.hasLaw_eval _)]
  simp

theorem Q_nonneg (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (P : Measure Ω) (b A : ℝ) (i : ℕ) :
    0 ≤ Q W v P b A i := mul_nonneg (size_pos i).le measureReal_nonneg

theorem Q_zero (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (b A : ℝ) :
    Q W v P b A 0 = 1 := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  simp [Q,size,below_zero]

theorem overshoot (z : ℝ) (i : ℕ) : z - root (i+1) ≤ weight i * |z| ^ 6 := by
  rcases le_or_gt z (root (i+1)) with hz | hz
  · exact (sub_nonpos.mpr hz).trans (mul_nonneg (weight_nonneg i) (by positivity))
  have hp := root_pos i
  have hz' := hp.trans hz
  rw [abs_of_pos hz',weight,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ z * z ^ 5 := mul_le_mul (sub_le_self _ hp.le)
      (pow_le_pow_left₀ hp.le hz.le _) (by positivity) hz'.le
    _ = z ^ 6 := by ring

theorem gap_step (h : IsPreBrownianReal W P) (hv : Grid v l c C)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (i : ℕ) :
    ∀ᵐ ω ∂P, gap W v b A (i+1) ω ≤ gap W v b A i ω +
      (below W v b A i).indicator (fun _ => reserve b A (i+1) - reserve b A i) ω -
      (below W v b A i).indicator (W (v (i+1)) - W (v i)) ω +
      weight i * |(W (v (i+1)) - W (v i)) ω|^6 := by
  filter_upwards [h.eval_zero_ae_eq_zero] with ω h0
  have hp := mul_nonneg (weight_nonneg i)
    (show 0 ≤ |(W (v (i+1)) - W (v i)) ω|^6 by positivity)
  unfold gap
  by_cases hω : ω ∈ below W v b A i
  · rw [Set.indicator_of_mem hω,Set.indicator_of_mem hω,Set.indicator_of_mem hω]
    by_cases hn : ω ∈ below W v b A (i+1)
    · rw [Set.indicator_of_mem hn]
      simp only [Pi.sub_apply] at hp ⊢
      linarith only [hp]
    · rw [Set.indicator_of_notMem hn]
      have hy : W (v i) ω ≤ boundary b A i := by
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simpa [hv.zero,h0,boundary,root_zero] using hb
        · exact hω i (mem_Icc.mpr ⟨hpos,le_rfl⟩)
      have hy' : boundary b A i ≤ boundary b A (i+1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (root_mono (Nat.le_succ i)) hA) _
      rw [Pi.sub_apply]
      unfold reserve
      linarith only [hy.trans hy',overshoot (W (v (i+1)) ω - W (v i) ω) i]
  · have hn : ω ∉ below W v b A (i+1) := fun h => hω (below_mono (Nat.le_succ i) h)
    rw [Set.indicator_of_notMem hn, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω,
      Set.indicator_of_notMem hω]
    simpa using hp

theorem Grid.D_step (hv : Grid v l c C) (h : IsPreBrownianReal W P)
    (hb : 0 ≤ b) (hA : 0 ≤ A) (hi : i < l) :
    D W v P b A (i+1) ≤ D W v P b A i +
      weight i * ((A+1)*Q W v P b A i + sixth C) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  have hm := below_meas h v b A i
  have hZ := h.hasLaw_sub (v (i+1)) (v i)
  have hC : (variance v i (i+1):ℝ) ≤ C := by
    rw [hv.variance_eq (Nat.le_succ i) hi]
    exact (hv.gap _ hi).2
  obtain ⟨h6,h6'⟩ := normal_moment hZ hC
  have hg := integrable_gap h v b A i
  have hz := (normal_integrable hZ).indicator₀ hm
  have hr := (integrable_const (reserve b A (i+1) - reserve b A i)).indicator₀ hm
  have hs := h6.const_mul (weight i)
  have ht := integral_mono_ae (integrable_gap h v b A (i+1))
    (((hg.add hr).sub hz).add hs) (gap_step h hv hb hA i)
  rw [integral_add' ((hg.add hr).sub hz) hs,integral_sub' (hg.add hr) hz,
    integral_add' hg hr, hv.indicator_centered h (Nat.le_succ i) hi b A, sub_zero,
    integral_indicator₀ hm, setIntegral_const, smul_eq_mul, integral_const_mul] at ht
  have ha : reserve b A (i+1) - reserve b A i ≤ (A+1) * (weight i * size i) := by
    unfold reserve boundary
    linarith only [mul_le_mul_of_nonneg_left (root_step i) (by positivity : 0 ≤ A+1)]
  unfold D Q
  linarith only [ht, mul_le_mul_of_nonneg_left ha
    (show 0 ≤ P.real (below W v b A i) from measureReal_nonneg),
    mul_le_mul_of_nonneg_left h6' (weight_nonneg i)]

end GraphClustering.BrownianBelow
end
