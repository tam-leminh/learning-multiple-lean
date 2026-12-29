module

public import EarlyCover

/-! Integrating the score restrictions over the prior. The error is independent of the estimator, observation space and feature dimension. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}


def ValidBounds (t : Probe.Design b (probeTolerance r)) (m n d : ℕ)
    (V A C l c₀ α η K D ξ : ℝ) : Prop :=
  0 < sigma m (clock l n) ∧ exp (-α*clock l n) ≤ 1 ∧
  testCost t m * ((n:ℝ)^2)⁻¹ ≤ ξ ∧
  (∀ i ∈ bins η K, Cutoffs l n 1 (cutoff m α (clock l n) (left η i) η K)) ∧
  (∑ i ∈ bins η K, budget t m n d V A C l c₀ α (left η i) η K D ^ (1/(2:ℝ))) ≤
      ENNReal.ofReal ξ

theorem eventually_bounds (hm : m = 2*d) (hm' : 0 < m) (hl : Tendsto levels atTop (𝓝 1))
    (hl' : ∀ᶠ n in atTop, levels n ≤ 1) (hα : 0 < α) (hα' : α < 1) (hη : 0 < η)
    (hξ : 0 < ξ) (t : Probe.Design b (probeTolerance r)) (V A C c₀ K D : ℝ) :
    ∀ᶠ n in atTop, ValidBounds t m n d V A C (levels n) c₀ α η K D ξ := by
  have hcut : ∀ᶠ n in atTop, ∀ i ∈ bins η K, Cutoffs (levels n) n 1
      (cutoff m α (clock (levels n) n) (left η i) η K) :=
    (eventually_all_finset _).mpr fun i _ => cutoff_size m hl _ _ _ _
  have htest := inv_square.const_mul (testCost t m)
  rw [mul_zero] at htest
  have hprice : Tendsto (fun n => ∑ i ∈ bins η K,
      budget t m n d V A C (levels n) c₀ α (left η i) η K D ^ (1/(2:ℝ))) atTop (𝓝 0) := by
    have h := fun i hi => (ENNReal.continuous_rpow_const (y := 1/(2:ℝ))).continuousAt.tendsto.comp
      (budget_zero hm hm' hl hl' hα hα' hη (left_range hη (K := K) (i := i) hi).1
        t V A C c₀ K D)
    simpa only [Function.comp_def,ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ) < 1/2),sum_const_zero]
      using tendsto_finsetSum (bins η K) h
  filter_upwards [(clock_inf hl).eventually (eventually_gt_atTop 0),
    hcut,htest.eventually_le_const hξ,hprice.eventually_le_const (ENNReal.ofReal_pos.mpr hξ)]
    with n hn hc hu hp
  exact ⟨sigma_pos hm' hn,exp_le_one_iff.mpr (by nlinarith),hu,hc,hp⟩

variable [Fintype G] [MeasurableSingletonClass G]

def Detection (μ : Measure Θ) (q : Measure G) (P : Θ → Experiment G X n p)
    (m : ℕ) (l α η K D ξ : ℝ) : Prop :=
  ∃ U : ℕ → Set (View G m n p), (∀ i ∈ bins η K, MeasurableSet (U i)) ∧
    (∀ i ∈ bins η K, reference q m n p (U i) ≤
      ENNReal.ofReal (rareCost m (clock l n) D (left η i-η))) ∧
    ∀ᵐ x ∂μ, Detects (P x) l α η K ξ U

theorem win_bound [IsProbabilityMeasure q] [IsProbabilityMeasure μ]
    (h : Valid μ q P c gap m d t l V A ξ C 1 c₀) (hp : Process P) (hc : Measurable c)
    {D : ℝ} (hd : Detection μ q P m l α η K D ξ)
    (ht : ∀ᵐ x ∂μ, Typical (P x) m l α η K ξ)
    (hv : ValidBounds t m n d V A C l c₀ α η K D ξ)
    (hξ : 0 < ξ) (hη : 0 < η) (ha : 4*η ≤ a) :
    maxSuccess μ P c (exp (-α*clock l n)) (fun x => win (P x) m l α a) ≤
      ENNReal.ofReal (5*ξ) := by
  obtain ⟨U,hu,hr,hd'⟩ := hd
  obtain ⟨hs,he,hi,hcut,hsum⟩ := hv
  have hm : ∀ᵐ x ∂μ, Covers (P x) (win (P x) m l α a) t l A (bins η K)
      (fun i => cutoff m α (clock l n) (left η i) η K) U (ENNReal.ofReal (4*ξ)) := by
    filter_upwards [h.family.laws,hd',ht] with x hx hd₁ ht₁
    exact cover hx.2 hξ hη ha hs hi hu hd₁ ht₁
  rw [show 5*ξ = 4*ξ + ξ by ring, ENNReal.ofReal_add (by positivity) hξ.le]
  exact (cover_bound h hp hc (exp_pos _) he hm hu hr (fun i hx =>
    ⟨cutoff_zero _ _ _ _ _ _,hcut i hx⟩)).trans (add_le_add le_rfl hsum)

omit [Fintype G] [MeasurableSingletonClass G] in
theorem typical_of_weights (hw : Weights E b) (hs : Probe.Side n p b)
    (hξ : 0 < ξ)
    (ht : ∀ H : Fin m → Probe.Op n, (∀ i, WeightOK (H i)) →
      (∀ i, Probe.tr ((H i)^4) ≤ b*n) →
      (standard m n p).real (outside (lowerSplit α (clock l n)) (sigma m (clock l n)) η K
        (score H)) < ξ) :
    Typical E m l α η K ξ := by
  intro v hv
  have hn := hs.hn
  have h (i : Fin m) := hw (v i) (hv i (Set.mem_univ _))
  have ht' := ht (E.H ∘ ctx v) (fun i => (h i).1)
    (fun i => (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mp (h i).2)
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hξ.le).mpr ht'.le

theorem choose_bins (hm : 0 < m) (hl : Tendsto levels atTop (𝓝 1)) (hb : 1 ≤ b)
    (hα : 0 < α) (hα' : α < 1) (ha : 0 < a) (hξ : 0 < ξ) :
    ∃ η K : ℝ, 0 < η ∧ 4*η ≤ a ∧ 4*η < K ∧ ∀ᶠ n in atTop, ∀ p, Probe.Side n p b →
      ∀ H : Fin m → Probe.Op n, (∀ i, WeightOK (H i)) →
        (∀ i, Probe.tr ((H i)^4) ≤ b*n) →
        (standard m n p).real (outside (lowerSplit α (clock (levels n) n))
          (sigma m (clock (levels n) n)) η K (score H)) < ξ := by
  obtain ⟨η,K,hη,hK,he⟩ := score_tight hm hl hb hα hα' hξ
  refine ⟨min η (a/4),K,by positivity,by linarith [min_le_right η (a/4)],
    by linarith [min_le_left η (a/4)],?_⟩
  exact he.mono fun n hn _ hs H hH ht => hn hs H hH ht _ K (min_le_left _ _) le_rfl

end GraphClustering.Early
end
