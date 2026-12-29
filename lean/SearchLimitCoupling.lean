module

public import SearchLimitGrid

/-! Transfer of the Brownian comparison to scores coupled on the finite prefix grid. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {m J : ℕ} {T : ℕ → ℝ} {t b u δ ε : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ → Ω → ℝ}
variable {L R H : ℕ → ℕ} {F : ℕ → (ℕ → ℝ) → ℝ} {Y : (ℝ≥0 → ℝ) → ℝ}
variable {e : ℕ → ℝ}


def failure (N : ℕ → Ω → ℝ) (J : ℕ) (u : ℝ) :=
  {z : Ω × Vector J | ∃ i ≤ J, u < |N i z.1 - pad z.2 i|}

theorem failure_meas (hm : ∀ i, Measurable (N i)) (J : ℕ) (u : ℝ) :
    MeasurableSet (failure N J u) := by
  simp only [failure,Set.ofPred_exists,Set.ofPred_and]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.inter
  · by_cases h : i ≤ J <;> simp [h]
  exact measurableSet_lt measurable_const (continuous_abs.measurable.comp
    (((hm i).comp measurable_fst).sub
      (((measurable_pi_apply i).comp (pad_meas J)).comp measurable_snd)))

structure Matched (m J : ℕ) (P : Measure Ω) (N : ℕ → Ω → ℝ) (u δ : ℝ) : Prop where
  meas : ∀ i, Measurable (N i)
  joint : ∃ ρ : Measure (Ω × Vector J), Coupling.Joint P (pathLaw m J) ρ ∧
    ρ.real (failure N J u) ≤ δ

theorem Matched.measurable (h : Matched m J P N u δ) :
    Measurable (fun ω i => N i ω) := Measurable.of_eval h.meas

theorem Matched.bracket [IsProbabilityMeasure P] (h : Matched m J P N u δ)
    (hu : 0 ≤ u) {G : (ℕ → ℝ) → ℝ} (hg : Statistic J G) (hm : Measurable G)
    {E : Set Ω} (he : MeasurableSet E)
    (hl : ∀ ω, t < G (fun i => N i ω) → ω ∈ E)
    (hr : ∀ ω, ω ∈ E → t ≤ G (fun i => N i ω)) :
    (pathLaw m J).real {x | t + (2*u+1) < G (pad x)} ≤ P.real E + δ ∧
    P.real E ≤ (pathLaw m J).real {x | t - (2*u+1) < G (pad x)} + δ := by
  obtain ⟨ρ,hρ,hf⟩ := h.joint
  let _ := hρ.prob
  have ha : HasLaw Prod.fst P ρ := ⟨measurable_fst.aemeasurable,hρ.left⟩
  have hb : HasLaw Prod.snd (pathLaw m J) ρ := ⟨measurable_snd.aemeasurable,hρ.right⟩
  have hh (z : Ω × Vector J) (hz : z ∉ failure N J u) :
      |G (fun i => N i z.1) - G (pad z.2)| ≤ 2 * u :=
    hg.close _ _ _ hu fun i hi => le_of_not_gt fun h' => hz ⟨i,hi,h'⟩
  have hE : ρ.real {z | z.1 ∈ E} = P.real E := ha.measureReal_eq (p := fun ω => ω ∈ E) he
  rw [← hE,
    ← hb.measureReal_eq (p := fun x => t + (2*u+1) < G (pad x))
      (measurableSet_lt measurable_const (hm.comp (pad_meas J))),
    ← hb.measureReal_eq (p := fun x => t - (2*u+1) < G (pad x))
      (measurableSet_lt measurable_const (hm.comp (pad_meas J)))]
  constructor
  · refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hf))
    intro z hz
    change t + (2*u+1) < G (pad z.2) at hz
    by_cases hd : z ∈ failure N J u
    · exact Or.inr hd
    exact Or.inl (hl z.1 (by linarith [(abs_le.mp (hh z hd)).1]))
  · refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl hf))
    intro z hz
    by_cases hd : z ∈ failure N J u
    · exact Or.inr hd
    exact Or.inl (show t - (2*u+1) < G (pad z.2) by
      linarith [(abs_le.mp (hh z hd)).2,hr z.1 hz])

/-- Any real threshold with the given scaled limit is allowed. Both tie conventions
are covered. The estimate is simultaneous over all matched score laws. -/
theorem Limit.uniform (h : Limit m T H F Y) (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (he : Tendsto (fun n => e n / √(m * T n)) atTop (𝓝 b))
    (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (H n) P N u (ε/2) →
      ∀ E : Set Ω, MeasurableSet E →
      (∀ ω, e n < F n (fun i => N i ω) → ω ∈ E) →
      (∀ ω, ω ∈ E → e n ≤ F n (fun i => N i ω)) →
      |P.real E - tail Y b| < ε := by
  have hh := (tendsto_const_nhds (x := 2*u+1)).div_atTop (norm_inf hT hm)
  have h₁ := he.add hh
  have h₂ := he.sub hh
  simp only [add_zero,sub_zero,← add_div,← sub_div] at h₁ h₂
  have hl := (h.grid_tail hm hT h₁).eventually_const_lt (sub_lt_self (tail Y b) (half_pos hε))
  have hr := (h.grid_tail hm hT h₂).eventually_lt_const (lt_add_of_pos_right (tail Y b) (half_pos hε))
  filter_upwards [hl,hr,h.stat] with n hln hrn hs
  intro Ω _ P _ N hn E hE hlt hle
  have hb := hn.bracket hu hs (h.meas n) hE hlt hle
  rw [abs_lt]
  constructor <;> linarith only [hb.1,hb.2,hln,hrn]

theorem Limit.uniform_strict (h : Limit m T H F Y) (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (he : Tendsto (fun n => e n / √(m * T n)) atTop (𝓝 b))
    (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (H n) P N u (ε/2) →
      |P.real {ω | e n < F n (fun i => N i ω)} - tail Y b| < ε := by
  filter_upwards [h.uniform hm hT he hu hε] with n hn
  intro Ω _ P _ N hN
  exact hn P N hN _ (measurableSet_lt measurable_const ((h.meas n).comp hN.measurable))
    (fun _ hh => hh) (fun _ hh => LT.lt.le hh)

variable {α : ℝ}

theorem fixed_threshold (hm : 0 < m) (hT : Tendsto T atTop atTop) (b : ℝ) :
    Tendsto (fun n => b * √(m * T n) / √(m * T n)) atTop (𝓝 b) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with n hn
  rw [mul_div_cancel_right₀ _ (by positivity)]

def near (l J : ℕ) (v : ℝ) (N : ℕ → Ω → ℝ) :=
  {ω | maximum l J (fun i => N i ω) ≤ maximum 0 l (fun i => N i ω) + v}

def ahead (l J : ℕ) (v : ℝ) (N : ℕ → Ω → ℝ) :=
  {ω | maximum (l+1) J (fun i => N i ω) + v < maximum 0 l (fun i => N i ω)}

def outside (l : ℕ) (S η K : ℝ) (N : ℕ → Ω → ℝ) :=
  {ω | maximum 0 l (fun i => N i ω) / S ∉ Set.Ico (3 * η) (K - η)}

/-- Appendix I, Step 2, with an arbitrary additive error negligible on the Brownian scale. -/
theorem upper_negligible (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (hα : 0 < α) (hα' : α < 1) (hl : AtScale T L α)
    (he : Tendsto (fun n => e n / √(m * T n)) atTop (𝓝 0)) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (boundaryHorizon (T n)) P N u (ε/2) →
      |P.real (near (L n) (boundaryHorizon (T n)) (e n) N) - (2 / π) * arcsin √α| < ε := by
  have h := gap_limit hm hT hα hα' hl hl (last_scale hT)
  have he' : Tendsto (fun n => -e n / √(m * T n)) atTop (𝓝 0) := by
    simpa only [neg_zero,neg_div] using he.neg
  rw [← chance_zero hα hα']
  filter_upwards [h.uniform hm hT he' hu hε] with n hn
  intro Ω _ P _ N hm'
  apply hn P N hm'
  · exact measurableSet_le ((maximum_meas _ _).comp hm'.measurable)
      (((maximum_meas _ _).comp hm'.measurable).add measurable_const)
  · intro ω hh
    unfold gap at hh
    simp only [near,Set.mem_ofPred_eq]
    linarith
  · intro ω hh
    simp only [near,Set.mem_ofPred_eq] at hh
    unfold gap
    linarith

/-- Exact ceiling split and logarithmic slack of Lemma 7. -/
theorem upper_uniform (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (hα : 0 < α) (hα' : α < 1) (C D : ℝ) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (boundaryHorizon (T n)) P N u (ε/2) →
      |P.real (near (upperSplit α C (T n)) (boundaryHorizon (T n)) (D * log (1+T n)) N) -
        (2 / π) * arcsin √α| < ε :=
  upper_negligible hm hT hα hα' (upper_scale hT hα C) (by
    simpa only [mul_zero,← mul_div_assoc] using (log_small hT hm).const_mul D) hu hε

/-- The lower-bound comparison uses the first late index strictly after the split. -/
theorem lower_uniform (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (hα : 0 < α) (hα' : α < 1) (b : ℝ) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (boundaryHorizon (T n)) P N u (ε/2) →
      |P.real (ahead (lowerSplit α (T n)) (boundaryHorizon (T n)) (b * √(m*T n)) N) -
        chance α b| < ε := by
  have h := gap_limit hm hT hα hα' (lower_scale hT hα) ((lower_scale hT hα).succ hT) (last_scale hT)
  filter_upwards [h.uniform hm hT (fixed_threshold hm hT b) hu hε] with n hn
  intro Ω _ P _ N hm'
  apply hn P N hm'
  · exact measurableSet_lt (((maximum_meas _ _).comp hm'.measurable).add measurable_const)
      ((maximum_meas _ _).comp hm'.measurable)
  · intro ω hh
    unfold gap at hh
    simp only [ahead,Set.mem_ofPred_eq]
    linarith
  · intro ω hh
    simp only [ahead,Set.mem_ofPred_eq] at hh
    unfold gap
    linarith

end GraphClustering.SearchLimit
end
