module

public import ArcLimit
public import InferenceCount

/-! A sharp lower bound for diminishing tolerances below the sample threshold. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cube GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {B₁ B₂ b α : ℝ} {levels : ℕ → ℝ} {k : ℕ} {S : CandidateNet.Setup F B₁}

variable {i j : Fin ℓ} {U : Set (Cube.Coords ℓ)} {z : Point i j g}
variable {r a u c : ℝ} {ps : ℕ → ℕ}


theorem window_critical (hw : CandidateNet.Window levels c) :
    Critical levels (c^3) := by
  refine ⟨hw.1,?_⟩
  filter_upwards [hw.2,eventually_gt_atTop 0] with n h hn
  have ha : 0 ≤ log n/n := div_nonneg (log_natCast_nonneg n) (by positivity)
  have hh : ((log n/n)^(1/3:ℝ))^3 = log n/n := by
    rw [← Real.rpow_mul_natCast ha]
    norm_num
  calc
    _ ≤ n * (c*(log n/n)^(1/3:ℝ))^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _) h 3) (by positivity)
    _ = _ := by rw [mul_pow,hh]; field_simp

theorem prior_miss {Θ Ω : Type} [MeasurableSpace Θ] [MeasurableSpace Ω]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (ν : Θ → Measure Ω)
    [∀ x, IsProbabilityMeasure (ν x)] (C : Θ → ℝ) (f : Estimator Ω)
    {y : ℝ≥0∞} (h : ∀ᵐ x ∂μ, failure (ν x) f (C x) t ≤ y) :
    1 ≤ y + best μ ν C t := by
  rw [add_comm, ← tsub_le_iff_right]
  refine le_trans ?_ (chance_le μ ν C t f)
  rw [← show (∫⁻ _ : Θ, 1 - y ∂μ) = 1 - y by simp]
  apply lintegral_mono_ae
  filter_upwards [h] with x hx
  refine (tsub_le_tsub_left hx 1).trans_eq ?_
  have hm : MeasurableSet {w | t < |f.output w - C x|} := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (f.measurable.sub_const _))
  rw [failure, ← prob_compl_eq_one_sub hm]
  simp [Inference.chance, Set.compl_ofPred]

omit [NeZero ℓ] in
theorem best_lower {E : Degree.Param ℓ} (he : E ∈ F.support) (hp : P.η = E)
    (h : Region P (F.lower E) (F.upper E) U z r K) (hl : 0 < l)
    (hv : ∀ x, IsProbabilityMeasure (graphView (h.pop l x) m n p)) :
    1 - best (uniform z r) (fun x => graphView (h.pop l x) m n p) Interval.coord t ≤
      tail F g m n p l t := by
  let _ := uniform_prob z h.radius
  rw [← best_target h l m n p]
  exact prior_to_tail he hp h hl hv fun f _ hh => prior_miss _ _ _ f hh

omit [NeZero ℓ] in
theorem tail_by_more (F : Classes ℓ) (g : Given) (hm : m ≤ k)
    (hn : 4 * F.R^2/F.δ ≤ n) (p : ℕ) (l t : ℝ) :
    tail F g k n p l t ≤ tail F g m n p l t := by
  have hs := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  refine le_iInf fun f => iInf_le_of_le
    (fun a => pull (MatrixSearch.General.measurable_firstView hm) (f a)) ?_
  refine iSup_mono fun P => iSup_mono fun hP => ?_
  have := original_prob P p F.positive (F.box _ hP.1) hn
  have := graph_prob P k n p
  rw [← failure_pull, (law_first P n p hm).map_eq]

omit [NeZero ℓ] in
theorem tail_one (F : Classes ℓ) (g : Given) (m p : ℕ) (hn : 4 * F.R^2/F.δ ≤ n)
    (l t : ℝ) : tail F g m n p l t ≤ 1 := by
  have hs := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  refine iInf_le_of_le (fun _ => deterministic (fun _ => 0) measurable_const)
    (iSup_le fun P => iSup_le fun hP => ?_)
  have := original_prob P p F.positive (F.box _ hP.1) hn
  have := graph_prob P m n p
  exact prob_le_one

omit [NeZero ℓ] in
/-- It suffices to apply Lemma 9 once at the largest insufficient count.
Discarding copies then handles all smaller counts, including zero. -/
theorem window_few (F : Classes ℓ) (g : Given) (hb : 1 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ levels : ℕ → ℝ, CandidateNet.Window levels c →
    ∀ m : ℕ, m < 2 * dimension ℓ g → ∀ ps : ℕ → ℕ,
    (∀ᶠ n in atTop, Probe.Side n (ps n) b) →
    ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) → Tendsto ε atTop (𝓝 0) →
      Tendsto (fun n => tail F g m n (ps n) (levels n) (ε n)) atTop (𝓝 1) := by
  have hsize := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  let k := 2 * dimension ℓ g - 1
  have hpos := minimum_pos F g
  have hk : k < 2 * dimension ℓ g := by unfold k; omega
  let _ : NeZero k := ⟨by unfold k; omega⟩
  obtain ⟨i,j,_,z,r,M,P,E,he,hp,h⟩ := prior_cube F g
  obtain ⟨c₀,h₀,hn⟩ := graph_necessity h hk hb
  let c := c₀^(1/3:ℝ)
  have hc : c^3 = c₀ := by
    unfold c
    rw [← Real.rpow_mul_natCast h₀.le]
    norm_num
  refine ⟨c,by unfold c; positivity,?_⟩
  intro levels hw m hm ps hs ε heps ht
  have hcrit := window_critical hw
  rw [hc] at hcrit
  have hbest := hn levels hcrit ε heps ht
  have hlo := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) hbest (Or.inr ENNReal.zero_ne_top)
  rw [tsub_zero] at hlo
  have hsize' := tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*F.R^2/F.δ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [hs,prior_kernel h k hw.1,hw.1.eventually_const_lt zero_lt_one,hsize']
      with n hps hv hl hn'
    refine le_trans (tsub_le_tsub_left (le_iSup_of_le (ps n) (le_iSup_of_le hps le_rfl)) 1) ?_
    exact (best_lower he hp h hl (hv _).2).trans
      (tail_by_more F g (show m ≤ k by unfold k; omega) hn' _ _ _)
  filter_upwards [hsize'] with n hn'
  exact tail_one F g m _ hn' _ _

end GraphClustering.GraphSample
end
