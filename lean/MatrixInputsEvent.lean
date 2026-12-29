module

public import MatrixGeoNet
public import ReplicateThree
public import ReplicateScales

/-! One event of standard Gaussian inputs works for every truth and candidate in Appendix I.
The exponential tail from the three-group likelihood argument gives uniform control. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Three GraphClustering.Replicate GraphClustering.Probe GraphClustering.Angular
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.MatrixInputs

variable {m n p : ℕ} {b : ℝ} {r : Rows n} {θ ϕ ψ : Law}

abbrev Latent (n p : ℕ) := Unit × E p × E n
abbrev Sources (m n p : ℕ) := Fin m → Latent n p
abbrev law (m n p : ℕ) := iid m (groupSource p n)

theorem group_probability (p n : ℕ) : IsProbabilityMeasure (groupSource p n) := by
  have hm : Measurable fun x : E p × E n => ((),x) := measurable_const.prodMk measurable_id
  exact ⟨by rw [groupSource, Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

theorem source_probability (m n p : ℕ) : IsProbabilityMeasure (law m n p) := by
  let _ := group_probability p n
  unfold law iid
  infer_instance

def threshold (b : ℝ) (n : ℕ) := √n * Path.scale n / (12 * b)

def single (r : Rows n) (p : ℕ) (b : ℝ) :=
  groupEvent r MatrixGeo.flat (threshold b n) p

def good (r : Rows n) (m p : ℕ) (b : ℝ) : Set (Sources m n p) :=
  {x | ∀ i, x i ∈ single r p b}

theorem measurable_single (r : Rows n) (p : ℕ) (b : ℝ) : MeasurableSet (single r p b) :=
  mkeep r _ measurable_snd.fst measurable_snd.snd _

theorem measurable_good (r : Rows n) (m p : ℕ) (b : ℝ) : MeasurableSet (good r m p b) := by
  rw [good, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (measurable_single _ _ _).preimage (measurable_pi_apply i)

theorem scale_small (hn : 0 < n) : Path.scale n ≤ 1 := by
  exact Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (show 1 ≤ n from hn)) (by norm_num)

theorem threshold_pos (hb : 1 ≤ b) (hn : 0 < n) : 0 < threshold b n := by
  have := scale_pos hn
  have : 0 < b := by linarith
  unfold threshold
  positivity

theorem threshold_size (hb : 1 ≤ b) (hs : Side n p b) :
    2 * threshold b n ≤ √n ∧ 2 * threshold b n ≤ √p := by
  have hb' : 0 < b := by linarith
  have hn := scale_small hs.hn
  have h : 2 * threshold b n * b ≤ √n := by
    have he : 2 * threshold b n * b = √n * Path.scale n / 6 := by
      unfold threshold
      field_simp
      ring
    rw [he]
    nlinarith [sqrt_nonneg (n:ℝ)]
  constructor
  · exact (le_mul_of_one_le_right (by have := threshold_pos hb hs.hn; positivity) hb).trans h
  · apply le_of_mul_le_mul_right _ hb'
    refine h.trans ?_
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt (by positivity)]
    exact ⟨by positivity, hs.aspect.trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))⟩

theorem threshold_ratio (hb : 1 ≤ b) (hn : 0 < n) :
    b * (2 * threshold b n) / √n = Path.scale n / 6 := by
  have : 0 < b := by linarith
  unfold threshold
  field_simp
  ring

def cost (m : ℕ) (b : ℝ) (n : ℕ) : ℝ≥0∞ :=
  m * (8 * ex (-(threshold b n)^2 / 16))

theorem single_bound (r : Rows n) (hb : 1 ≤ b) (hs : Side n p b) :
    groupSource p n (single r p b)ᶜ ≤ 8 * ex (-(threshold b n)^2 / 16) := by
  have hm : Measurable fun x : E p × E n => ((),x) := measurable_const.prodMk measurable_id
  rw [groupSource, Measure.map_apply hm (measurable_single r p b).compl]
  have ht := threshold_size hb hs
  have hu := threshold_pos hb hs.hn
  exact drop_bound r MatrixGeo.flat hu hs.hn hs.hp (by linarith [ht.1]) (by linarith [ht.2])

theorem failure_bound (r : Rows n) (m : ℕ) (hb : 1 ≤ b) (hs : Side n p b) :
    law m n p (good r m p b)ᶜ ≤ cost m b n := by
  let _ := group_probability p n
  let bad (i : Fin m) := (fun x : Sources m n p => x i) ⁻¹' (single r p b)ᶜ
  refine (measure_mono (t := ⋃ i, bad i) ?_).trans
    ((measure_iUnion_fintype_le _ _).trans ?_)
  · intro x hx
    by_contra h
    exact hx fun i => not_not.mp fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hh (i : Fin m) : law m n p (bad i) ≤ 8 * ex (-(threshold b n)^2 / 16) := by
    have h := measurePreserving_eval (fun _ => groupSource p n) i
    exact (h.measure_preimage (measurable_single r p b).compl.nullMeasurableSet).le.trans
      (single_bound r hb hs)
  refine (sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

theorem threshold_tendsto (hb : 1 ≤ b) : Tendsto (threshold b) atTop atTop := by
  have h : Tendsto (fun n : ℕ => (n:ℝ) ^ (1/6:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/6)).comp tendsto_natCast_atTop_atTop
  have he : threshold b = fun n : ℕ => (n:ℝ) ^ (1/6:ℝ) / (12*b) := by
    funext n
    rw [threshold, Path.scale, Real.sqrt_eq_rpow, ← Real.rpow_add' (by positivity)
      (by norm_num : 1/2 + -(1/3:ℝ) ≠ 0)]
    ring_nf
  rw [he]
  exact h.atTop_div_const (by linarith)

theorem cost_zero (m : ℕ) (hb : 1 ≤ b) : Tendsto (cost m b) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp (threshold_tendsto hb)
  have hh : Tendsto (fun n => -(threshold b n)^2 / 16) atTop atBot := by
    simp only [neg_div]
    exact tendsto_neg_atTop_atBot.comp (h.atTop_div_const (by norm_num : (0:ℝ) < 16))
  have he : Tendsto (fun n => ex (-(threshold b n)^2 / 16)) atTop (𝓝 0) := by
    simpa only [ex, Function.comp_apply, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hh)
  have hu := ENNReal.Tendsto.const_mul (a := 8) he (Or.inr (by finiteness))
  unfold cost
  simpa only [mul_zero] using
    ENNReal.Tendsto.const_mul (a := m) hu (Or.inr (by finiteness))

theorem uniform_failure (m : ℕ) (hb : 1 ≤ b) :
    Tendsto (fun n => ⨆ p : ℕ, ⨆ _ : Side n p b, ⨆ r : Rows n,
      law m n p (good r m p b)ᶜ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (cost_zero m hb) (fun _ => bot_le) ?_
  exact fun _ => iSup_le fun _ => iSup_le fun hs => iSup_le fun r => failure_bound r m hb hs

theorem success_lower (r : Rows n) (m : ℕ) (hb : 1 ≤ b) (hs : Side n p b) :
    1 - cost m b n ≤ law m n p (good r m p b) := by
  let _ := source_probability m n p
  have h := failure_bound r m hb hs
  rw [measure_compl (measurable_good _ _ _ _) (measure_ne_top _ _), measure_univ] at h
  exact tsub_le_iff_right.mpr (tsub_le_iff_left.mp h)

theorem high_probability (m : ℕ) (hb : 1 ≤ b)
    {N P : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ k in atTop, Side (N k) (P k) b) (rows : ∀ k, Rows (N k)) :
    Tendsto (fun k => law m (N k) (P k) (good (rows k) m (P k) b)) atTop (𝓝 1) := by
  have h : Tendsto (fun k => 1 - cost m b (N k)) atTop (𝓝 1) := by
    simpa only [tsub_zero, Function.comp_apply] using
      (ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) ((cost_zero m hb).comp hN)
        (Or.inr ENNReal.zero_ne_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [hs] with k hk
    exact success_lower (rows k) m hb hk
  exact Eventually.of_forall fun k => by
    let _ := source_probability m (N k) (P k)
    exact prob_le_one

theorem single_keep (θ : Law) (hb : 1 ≤ b) (hn : 0 < n)
    {x : Latent n p} (hx : x ∈ single r p b) :
    Keep r θ (2 * threshold b n) x.2.1 x.2.2 := by
  have ht := threshold_pos hb hn
  constructor
  · exact hx.1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  intro k
  have hq : MatrixGeo.flat.q k = 1 := by
    fin_cases k <;> norm_num [MatrixGeo.flat, MatrixGeo.point, MatrixGeo.variances]
  have h := hx.2 k
  rw [block_eq, hq, one_mul] at h
  rw [block_eq, abs_mul, abs_of_nonneg (θ.lower k), mul_assoc]
  exact mul_le_mul (θ.upper k) h (abs_nonneg _) (by norm_num)

theorem single_radial (hb : 1 ≤ b) (hs : Side n p b)
    {x : Latent n p} (hx : x ∈ single r p b) :
    |‖U x.2.1‖^2 - 1| ≤ Path.scale n / 6 := by
  have ht := threshold_pos hb hs.hn
  have hw := (single_keep MatrixGeo.flat hb hs.hn hx).1
  exact (hw.compare hs.hn hs.hp hb hs.aspect (by positivity)).trans_eq
    (threshold_ratio hb hs.hn)

theorem single_block (θ : Law) (hb : 1 ≤ b) (hn : 0 < n)
    {x : Latent n p} (hx : x ∈ single r p b) (k : GroupIndex) :
    |(∑ i ∈ r.part k, scaleRows r θ x.2.2 i ^ 2) / (r.part k).card - θ.q k| ≤
      Path.scale n := by
  have hcard : 3 * ((r.part k).card : ℝ) = n := by exact_mod_cast r.balanced k
  have hc : 0 < ((r.part k).card : ℝ) := by
    have : (0:ℝ) < n := by positivity
    linarith
  rw [div_sub' hc.ne', mul_comm _ (θ.q k), abs_div, abs_of_pos hc, div_le_iff₀ hc]
  refine ((single_keep θ hb hn hx).2 k).trans ?_
  have ht : 2 * (2 * threshold b n) * √n = Path.scale n * n / (3 * b) := by
    rw [threshold]
    have : 0 < b := by linarith
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  rw [ht, div_le_iff₀ (by linarith), ← hcard]
  have h := scale_pos hn
  nlinarith [mul_nonneg (mul_nonneg h.le hc.le) (sub_nonneg.mpr hb)]

end GraphClustering.MatrixInputs
end
