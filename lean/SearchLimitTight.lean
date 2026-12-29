module

public import SearchLimitCoupling

/-! The normalized early maximum stays in fixed bins of Appendix J with high probability. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {m J : ℕ} {T : ℕ → ℝ} {t b u δ ε : ℝ}
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ → Ω → ℝ}
variable {α : ℝ}


theorem first_tail (hα : 0 < α) (b : ℝ) :
    tail (first α) b = (Reflection.folded α.toNNReal).real (Set.Ioi b) :=
  (Reflection.brownian_max brownian (toNNReal_pos.mpr hα)).measureReal_eq
    (p := fun x => b < x) measurableSet_Ioi

theorem first_start (hα : 0 < α) : tail (first α) 0 = 1 := by
  rw [first_tail hα, measureReal_def, Reflection.folded_tail _ le_rfl]
  have hh : 2 * gaussianReal 0 α.toNNReal (Set.Ioi 0) = 1 :=
    Reflection.gaussian_fair (toNNReal_pos.mpr hα).ne' HasLaw.id
  rw [hh, ENNReal.toReal_one]

theorem first_tail_continuous (hα : 0 < α) : Continuous (tail (first α)) := by
  have h := toNNReal_pos.mpr hα
  let _ := Reflection.folded_null h
  have h₁ : AEMeasurable (first α) law := (Reflection.brownian_max brownian h).aemeasurable
  have h₂ (b : ℝ) : law {ω | first α ω = b} = 0 :=
    ((Reflection.brownian_max brownian h).measure_eq (p := fun x => x = b)
      (measurableSet_singleton b)).trans (measure_singleton _)
  have he : tail (first α) = fun b => 1 - law.real {ω | first α ω ≤ b} := by
    ext b
    rw [← probReal_compl_eq_one_sub₀ (nullMeasurableSet_le h₁ aemeasurable_const)]
    unfold tail
    congr 1
    ext
    simp
  rw [he]
  exact continuous_const.sub (Reflection.continuous_cdf h₁ h₂)

theorem first_tail_top (hα : 0 < α) :
    Tendsto (tail (first α)) atTop (𝓝 0) := by
  let μ := Reflection.folded α.toNNReal
  have h := tendsto_measure_iInter_atTop (μ := μ) (s := Set.Ioi)
    (fun _ => measurableSet_Ioi.nullMeasurableSet) (fun _ _ h => Set.Ioi_subset_Ioi h)
    ⟨0, measure_ne_top _ _⟩
  have he : (⋂ b : ℝ, Set.Ioi b) = ∅ :=
    Set.eq_empty_of_forall_notMem fun x hx => lt_irrefl x (Set.mem_iInter.mp hx x)
  rw [he, measure_empty] at h
  have hh := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at hh
  exact hh.congr fun b => (first_tail hα b).symm

theorem first_window (hα : 0 < α) (hε : 0 < ε) :
    ∃ a B : ℝ, 0 < a ∧ a < B ∧
      1 - ε < tail (first α) a ∧ tail (first α) B < ε := by
  have hl := (first_tail_continuous hα).tendsto 0
  rw [first_start hα] at hl
  have hp := (hl.comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).eventually_const_lt
    (sub_lt_self 1 hε)
  obtain ⟨n,hn⟩ := hp.exists
  let a := 1 / ((n:ℝ)+1)
  obtain ⟨B,hB,hB'⟩ := ((eventually_gt_atTop a).and
    ((first_tail_top hα).eventually_lt_const hε)).exists
  exact ⟨a,B,by unfold a; positivity,hB,hn,hB'⟩

theorem first_uniform (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (hα : 0 < α) (hα' : α < 1) (b : ℝ) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (boundaryHorizon (T n)) P N u (ε/2) →
      |P.real {ω | b * √(m*T n) < maximum 0 (lowerSplit α (T n)) (fun i => N i ω)} -
        (Reflection.folded α.toNNReal).real (Set.Ioi b)| < ε := by
  have hl := (lower_split_range hT hα hα').mono fun _ hh => hh.2.le
  rw [← first_tail hα]
  exact (first_limit hm hT hα (lower_scale hT hα) hl).uniform_strict hm hT
    (fixed_threshold hm hT b) hu hε

theorem outside_le [IsProbabilityMeasure P] {l : ℕ} {a B S η K : ℝ} (hS : 0 < S)
    (ha : 3 * η ≤ a) (hB : B < K - η) (hm : Measurable (fun ω i => N i ω)) :
    P.real (outside l S η K N) ≤
      1 - P.real {ω | a * S < maximum 0 l (fun i => N i ω)} +
      P.real {ω | B * S < maximum 0 l (fun i => N i ω)} := by
  have hm' : MeasurableSet {ω | a * S < maximum 0 l (fun i => N i ω)} :=
    measurableSet_lt measurable_const ((maximum_meas 0 l).comp hm)
  rw [← probReal_compl_eq_one_sub hm']
  refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
  intro ω h
  by_cases hx : a * S < maximum 0 l (fun i => N i ω)
  · right
    have hl := ha.trans ((lt_div_iff₀ hS).mpr hx).le
    have hr : K - η ≤ maximum 0 l (fun i => N i ω) / S :=
      le_of_not_gt fun ht => h ⟨hl,ht⟩
    exact (lt_div_iff₀ hS).mp (hB.trans_le hr)
  exact Or.inl hx

/-- The interval can be enlarged after fixing the desired probability. In particular
one can take η strictly smaller than both 1 and b/4, as in Appendix J. -/
theorem tight_uniform (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (hα : 0 < α) (hα' : α < 1) (hu : 0 ≤ u) (hε : 0 < ε) :
    ∃ η₀ K₀ : ℝ, 0 < η₀ ∧ 4 * η₀ < K₀ ∧ ∀ᶠ n in atTop,
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ → Ω → ℝ), Matched m (boundaryHorizon (T n)) P N u (ε/8) →
      ∀ η K : ℝ, η ≤ η₀ → K₀ ≤ K →
        P.real (outside (lowerSplit α (T n)) √(m*T n) η K N) < ε := by
  have he : 0 < ε/4 := by positivity
  obtain ⟨a,B,ha,hB,hl,hr⟩ := first_window hα he
  rw [first_tail hα] at hl hr
  refine ⟨a/3,B+a+1,by positivity,by linarith,?_⟩
  filter_upwards [first_uniform hm hT hα hα' a hu he, first_uniform hm hT hα hα' B hu he,
    hT.eventually (eventually_gt_atTop 0)] with n hn hn' ht
  intro Ω _ P _ N hN η K hη hK
  refine (outside_le (a := a) (B := B) (by positivity) (by linarith) (by linarith)
    hN.measurable).trans_lt ?_
  rw [show ε/8 = ε/4/2 by ring] at hN
  linarith only [(abs_lt.mp (hn P N hN)).1,(abs_lt.mp (hn' P N hN)).2,hl,hr]

end GraphClustering.SearchLimit
end
