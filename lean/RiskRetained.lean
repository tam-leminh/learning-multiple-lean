module

public import SearchLimitLower
public import FewMiss
public import ShortGaussianClock
public import BrownianSurvive

/-! Lemma 12(ii), Step 1. Keep a quantitative fraction of the initial
draws by a uniform Brownian comparison for all residual scores. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
  GraphClustering.SearchLimit GraphClustering.GaussianPath GraphClustering.Few
  GraphClustering.Probe GraphClustering.Cycle
open scoped Topology NNReal ENNReal Classical RealInnerProductSpace
namespace GraphClustering.RiskRetained

variable {m n p J : ℕ} {a B δ d : ℝ}

def couplingCost (B T : ℝ) : ℝ :=
  Coupling.coefficient B 1 * exp (-T^(1/4:ℝ) / 4)

/-- Match all prefixes at once, retaining the rate of Corollary 23. -/
theorem score_match (m : ℕ) (hB : 1 ≤ B) :
    ∀ᶠ n in atTop, ∀ {p : ℕ}, Side n p B → ∀ (H : Fin m → Op n),
      (∀ i, Controlled B (H i)) →
      Matched m (last 1 n) (standard m n p) (Replicate.score H) m
        (couplingCost B (clock 1 n)) := by
  have ht : Tendsto (clock 1) atTop atTop := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  have h := Coupling.corollary23_rate zero_lt_one hB (le_refl 0) 1 ht (clock_range (fun _ => 1))
  filter_upwards [h, prefix_count m ht] with n hn hs
  intro p hp H hH
  let _ : NeZero n := ⟨hp.hn.ne'⟩
  let _ : NeZero p := ⟨hp.hp.ne'⟩
  let J := last 1 n
  let G := fun i => entries (H i)
  have hs' : ∀ i, (G i).IsSymm := fun i => symm_entries (hH i).1.symm
  have h₂ : ∀ i, ((G i)^2).trace = (n:ℝ) :=
    fun i => (trace_entries_pow (H i) 2).trans (hH i).1.trace
  have h₄ : ∀ i, ((G i)^4).trace ≤ B*n := fun i =>
    (trace_entries_pow (H i) 4).trans_le
      ((div_le_iff₀ (by exact_mod_cast hp.hn : 0 < (n:ℝ))).mp (hH i).2)
  have hd := zero_hyp hs' h₂ h₄ hB p J
  have hc : Coupling.cutoff 1 (clock 1 n) = 4^J := by
    rw [Coupling.cutoff,Coupling.horizon_one]
    rfl
  rw [← hc] at hd
  have hh := hn (zeroArray p J hs') Prod.snd (aspect hp le_rfl) hd hs
  rw [hc] at hh
  obtain ⟨ρ,hρ,hf⟩ := hh
  have hprefix := (prefix_match_both (zero_prefix hs' h₂ p J) hρ (hf 1 zero_lt_one)).2
  simp only [neg_mul,one_mul,Coupling.quarter] at hprefix
  refine hprefix.push (bundle_law m n p) (mscore H) ?_
  intro i hi z
  change pad (J := J) (fun j => residual G j z) i = residual G i z
  exact pad_eq (fun k => residual G k z) hi

def stay {Ω : Type*} (J : ℕ) (κ : ℕ → ℝ) (N : ℕ → Ω → ℝ) : Set Ω :=
  {ω | ∀ i ∈ Icc 1 J, N i ω ≤ κ i}

theorem measurable_stay {Ω : Type*} [MeasurableSpace Ω] {N : ℕ → Ω → ℝ}
    (hN : ∀ i, Measurable (N i)) (J : ℕ) (κ : ℕ → ℝ) :
    MeasurableSet (stay J κ N) := by
  simp only [stay,Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurableSet_le (hN i) measurable_const

/-- A coupling with prefix error at most u yields a lower bound by the
Brownian grid at the lowered boundary, minus the coupling failure probability. -/
theorem grid_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N : ℕ → Ω → ℝ} {u : ℝ}
    (h : Matched m J μ N u δ) (κ : ℕ → ℝ) :
    SearchLimit.law.real {ω | ∀ i ∈ Icc 1 J, ω (time m i) ≤ κ i - u} ≤
      μ.real (stay J κ N) + δ := by
  obtain ⟨ρ,hρ,hf⟩ := h.joint
  let _ := hρ.prob
  have hl : HasLaw Prod.fst μ ρ := ⟨measurable_fst.aemeasurable,hρ.left⟩
  have hr : HasLaw Prod.snd (pathLaw m J) ρ := ⟨measurable_snd.aemeasurable,hρ.right⟩
  have hg : HasLaw (fun ω (i : Fin (J+1)) => ω (time m i)) (pathLaw m J) SearchLimit.law :=
    brownian_grid pre_brownian _
  let U := stay J (fun i => κ i - u) (fun i (x : SearchLimit.Vector J) => pad x i)
  have hU : MeasurableSet U :=
    measurable_stay (fun i => (measurable_pi_apply i).comp (pad_meas J)) J _
  have hL := hl.measureReal_eq (p := fun ω => ω ∈ stay J κ N) (measurable_stay h.meas J κ)
  have hR := hr.measureReal_eq (p := fun x => x ∈ U) hU
  have hG := hg.measureReal_eq (p := fun x => x ∈ U) hU
  refine le_trans ?_ (add_le_add hL.le le_rfl)
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add le_rfl hf))
  refine le_trans ?_ (hR.ge.trans (measureReal_mono ?_))
  · refine le_trans ?_ hG.le
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω i hi
    change pad (J := J) (fun j => ω (time m j)) i ≤ κ i - u
    rw [pad_eq (fun j => ω (time m j)) (mem_Icc.mp hi).2]
    exact hω i hi
  intro z hz
  by_cases he : z ∈ SearchLimit.failure N J u
  · exact Or.inr he
  left
  intro i hi
  have hc : |N i z.1 - pad z.2 i| ≤ u :=
    le_of_not_gt fun hn => he ⟨i,(mem_Icc.mp hi).2,hn⟩
  have hb : pad z.2 i ≤ κ i - u := hz i hi
  linarith only [hb,(abs_le.mp hc).2]

/-- Uniform lower bound on the actual harmonic clock, with m units reserved
for the prefix coupling. -/
theorem grid_bound (hm : 0 < m) (ha : 0 < a) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∃ d : ℝ, 0 < d ∧ ∀ J : ℕ, 0 < J →
      d / √(J:ℝ) ≤ SearchLimit.law.real {ω | ∀ i ∈ Icc 1 J,
        ω (time m i) ≤ b - a*(i:ℝ)^(1/4:ℝ) - m} := by
  obtain ⟨b₁,hb₁,h⟩ := brownian_survive.{0} a (m/4) (2*m) ha (by positivity)
  refine ⟨b₁+m,by linarith [Nat.cast_nonneg (α := ℝ) m],?_⟩
  intro b hb
  obtain ⟨d,hd,hs⟩ := h (b-(m:ℝ)+1) (by linarith)
  refine ⟨d,hd,?_⟩
  intro J hJ
  have h₀ : time m 0 = 0 := by ext; change cycleTime m 0 = 0; simp [cycleTime]
  refine (hs pre_brownian (time m) J h₀ hJ (fun i _ => ShortGaussian.time_step m i)).trans
    (measureReal_mono ?_)
  intro ω hω i hi
  linarith only [hω i hi]

theorem compare_horizon (ht : 16 ≤ clock 1 n) (hd : 0 < d) :
    d / (2 * √(clock 1 n)) ≤ d / √(last 1 n:ℝ) := by
  have hl : 1/2 ≤ log 2 := by
    have ht' := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1 by norm_num)
    norm_num at ht'
    linarith
  have hJ : 0 < last 1 n := last_ge ht
  have hT : 0 ≤ clock 1 n := by linarith
  refine div_le_div_of_nonneg_left hd.le (by positivity) (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
  rw [mul_pow,sq_sqrt hT]
  linarith only [last_scale (show 1 ≤ clock 1 n by linarith),
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (last 1 n)), hT]

/-- Both losses fit in half the lower bound obtained from the grid. -/
theorem costs (B : ℝ) {D : ℝ} (hD : 0 ≤ D) (hd : 0 < d) :
    ∀ᶠ n in atTop,
      couplingCost B (clock 1 n) + D * ((n:ℝ)^2)⁻¹ ≤ d / (4 * √(clock 1 n)) := by
  have hT : Tendsto (clock 1) atTop atTop := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).bound
    (by norm_num : (0:ℝ) < 1/4)
  let K := |Coupling.coefficient B 1| + D
  filter_upwards [hT.eventually hl, hT.eventually (eventually_gt_atTop 0),
    (tendsto_sqrt_atTop.comp hT).eventually (eventually_ge_atTop (4*K/d)),
    eventually_gt_atTop 0] with n hu ht hk hn
  let T := clock 1 n
  have hpos : 0 < T := ht
  have hnp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs : T ≤ (n:ℝ)^2 := by
    have hc : T ≤ log n / 6 := clock_bound hn 1
    nlinarith [log_le_sub_one_of_pos hnp,sq_nonneg ((n:ℝ)-1)]
  have he : exp (-T^(1/4:ℝ) / 4) ≤ T⁻¹ := by
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos
      (by positivity : 0 < clock 1 n^(1/4:ℝ))] at hu
    rw [neg_div,exp_neg]
    apply inv_anti₀ hpos
    exact (log_le_iff_le_exp hpos).mp (by unfold T; linarith [(le_abs_self _).trans hu])
  have hK : 4*K ≤ √T * d := (div_le_iff₀ hd).mp hk
  calc
    _ ≤ K * T⁻¹ := by
      rw [show K = |Coupling.coefficient B 1| + D from rfl,add_mul]
      apply add_le_add
      · exact mul_le_mul (le_abs_self _) he (by positivity) (abs_nonneg _)
      · exact mul_le_mul_of_nonneg_left (inv_anti₀ hpos hs) hD
    _ ≤ d / (4 * √T) := by
      rw [← div_eq_mul_inv, div_le_div_iff₀ hpos (by positivity)]
      have hc := mul_le_mul_of_nonneg_right hK (sqrt_nonneg T)
      nlinarith only [hc, congrArg (d * ·) (sq_sqrt hpos.le)]

/-- Passing all residual tests costs at most the per-design test budget
after fixing a retained tuple of the initial draws. -/
theorem conditional {G X : Type} [MeasurableSpace G] [MeasurableSpace X]
    {P : Experiment G X n p} {D A η : ℝ} {t : Design B D} (hk : P.Kept m t 1 A η)
    {v : Fin m → G × X} (hv : v ∈ initialSet P.gate m) (κ : ℕ → ℝ) :
    (standard m n p).real (stay (last 1 n) κ (Replicate.score (P.H ∘ ctx v))) ≤
      (standard m n p).real (Prod.mk v ⁻¹' (event P m t 1 A κ)) +
        testCost t m * ((n:ℝ)^2)⁻¹ := by
  have ht : (standard m n p).real (P.failed t A v) ≤ testCost t m * ((n:ℝ)^2)⁻¹ := by
    have hp := t.prefactor_pos
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
      (by unfold testCost; positivity)).mp (hk.tests v hv).2
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _))
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ht))
  intro Z hZ
  by_cases he : Z ∈ P.failed t A v
  · exact Or.inr he
  exact Or.inl ⟨hv,of_not_not he,hZ⟩

/-- Integrate a lower bound on every retained section, keeping the
initial probability as a multiplicative factor. -/
theorem integrate {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set U} {E : Set (U × V)} {c : ℝ}
    (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hi : ENNReal.ofReal (1/2) ≤ μ D)
    (hc : ∀ u ∈ D, c ≤ ν.real (Prod.mk u ⁻¹' E)) :
    ENNReal.ofReal (c / 2) ≤ (μ.prod ν) E := by
  rw [Measure.prod_apply hE,div_eq_mul_one_div c,ENNReal.ofReal_mul' (by norm_num)]
  refine le_trans (mul_le_mul_right hi _) ?_
  rw [← setLIntegral_const,← lintegral_indicator hD]
  apply lintegral_mono
  intro u
  by_cases hu : u ∈ D
  · rw [Set.indicator_of_mem hu]
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr (hc u hu)
  simp [hu]

/-- Lemma 12(ii), Step 1. Fix a test design, then take the sample size
large uniformly over all admissible dimensions, experiments and test scales.
The constant c and the minimum intercept are independent of the design. -/
theorem retained (hm : 0 < m) (hB : 1 ≤ B) (ha : 0 < a) :
    ∃ b₀ : ℝ, 1 < b₀ ∧ ∀ b ≥ b₀, ∃ c : ℝ, 0 < c ∧
      ∀ {D : ℝ} (t : Design B D), ∀ᶠ n in atTop,
      ∀ {G X : Type} [MeasurableSpace G] [MeasurableSpace X] [Fintype G]
        [MeasurableSingletonClass G] {p : ℕ} {P : Experiment G X n p} {A η : ℝ},
      η ≤ 1/2 → P.Kept m t 1 A η → Side n p B → Weights P B →
      ENNReal.ofReal (c / √(clock 1 n)) ≤
        sampling P m (event P m t 1 A (fun j => b - a*(j:ℝ)^(1/4:ℝ))) := by
  obtain ⟨b₀,hb₀,hgrid⟩ := grid_bound hm ha
  refine ⟨b₀,hb₀,?_⟩
  intro b hb
  obtain ⟨d,hd,hg⟩ := hgrid b hb
  refine ⟨d/8,by positivity,?_⟩
  intro D t
  have hT : Tendsto (clock 1) atTop atTop := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  have hp : 0 ≤ testCost t m := mul_nonneg (Nat.cast_nonneg m) t.prefactor_pos.le
  filter_upwards [score_match m hB,costs B hp hd,hT.eventually (eventually_ge_atTop 16)]
    with n hmatch hc ht
  intro G X _ _ _ _ p P A η hη hk hs hw
  let κ := fun j : ℕ => b - a*(j:ℝ)^(1/4:ℝ)
  have := hk.initial.prob
  have hmD : MeasurableSet (initialSet P.gate m) :=
    MeasurableSet.univ_pi fun _ => hk.initial.measurable
  have hi : ENNReal.ofReal (1/2) ≤ iid m P.source (initialSet P.gate m) :=
    (ENNReal.ofReal_le_ofReal (by linarith : (1:ℝ)/2 ≤ 1-η)).trans hk.retained
  rw [show d/8 / √(clock 1 n) = d / (4 * √(clock 1 n)) / 2 by ring]
  refine integrate hmD (mevent hk κ) hi ?_
  intro v hv
  have hw' : ∀ i, Controlled B ((P.H ∘ ctx v) i) :=
    fun i => hw (v i) (hv i (Set.mem_univ _))
  have hcomp := grid_transfer (hmatch hs (P.H ∘ ctx v) hw') κ
  have hgrid' := (compare_horizon ht hd).trans ((hg _ (last_ge ht)).trans hcomp)
  have hcond := conditional hk hv κ
  rw [show d / (2 * √(clock 1 n)) = 2 * (d / (4 * √(clock 1 n))) by ring] at hgrid'
  linarith only [hgrid',hcond,hc]

/-- Complement form for the excluded-mass field of `Few.Small`. -/
theorem excluded {G X : Type} [MeasurableSpace G] [MeasurableSpace X] [Fintype G]
    [MeasurableSingletonClass G] {P : Experiment G X n p} {D A η q : ℝ}
    {t : Design B D} {κ : ℕ → ℝ} (hk : P.Kept m t 1 A η)
    (hr : ENNReal.ofReal q ≤ sampling P m (event P m t 1 A κ)) :
    sampling P m (event P m t 1 A κ)ᶜ ≤ ENNReal.ofReal (1 - q) := by
  let _ := sampling_prob hk
  have h : q ≤ (sampling P m).real (event P m t 1 A κ) :=
    (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hr
  have hu : q ≤ 1 := h.trans (by
    rw [measureReal_def]
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.one_ne_top).mpr prob_le_one
      |>.trans_eq ENNReal.toReal_one)
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (sub_nonneg.mpr hu),
    ← measureReal_def,measureReal_compl (mevent hk κ)]
  simpa using sub_le_sub_left h 1

end GraphClustering.RiskRetained
end
