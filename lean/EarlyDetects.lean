module

public import EarlyMatch
public import EarlyBound

/-! Pass from the coupled score comparison to an observable event with controlled reference probability. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cycle GraphClustering.Probe GraphClustering.Cycle.ScaleData
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable {m n d j k p : ℕ} {l T b r A α V W C c₀ ε ξ a η z K : ℝ} {levels : ℕ → ℝ}
variable {P : Θ → Experiment G X n p} {E : Experiment G X n p} {q : Measure G}
variable {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {κ : ℕ → ℝ}
variable {I : Type} {R : I → G → Op n} {L : ℕ → Finset I}


def Selected (E : Experiment G X n p) (R : I → G → Op n) (L : ℕ → Finset I)
    (m : ℕ) (b C l : ℝ) : Prop :=
  ∀ v ∈ initialSet E.gate m, ∃ (y : ℕ → I) (w : Fin m → Spike n p),
    (∀ i, Few.Controlled b (E.H (ctx v i))) ∧
    means E.model (lat v) = (fun i => data (w i)) ∧
    ∀ j ∈ Icc 1 (last l n), y j ∈ L j ∧
      ∀ i, Regular b (R (y j) (ctx v i)) (w i) ∧
        |(w i).rate (R (y j) (ctx v i))| ≤ 1+C*log n*(n:ℝ)^(-1/3:ℝ) ∧
        |(w i).rate (R (y j) (ctx v i))-1| ≤ ((4:ℝ)^j)⁻¹ ∧
        |Path.innerTrace (entries (R (y j) (ctx v i))) (entries (E.H (ctx v i)))-1| ≤
          ((4:ℝ)^j)⁻¹

theorem selected_detects (h : Selected E R L m b C l)
    (hb : 1 ≤ b) (hc : b^2 ≤ C) (hs : Side n p b) (hl : 1 ≤ log n)
    (he : Comparison m n p C l ξ) (hj : lowerSplit α (clock l n) ≤ last l n)
    (ht : 124 * log (1+clock l n) ≤ η * sigma m (clock l n)) :
    Detects E l α η K ξ (fun i => trigger m p R L b (last l n)
      ((left η i - η) * sigma m (clock l n))) := by
  intro v hv
  obtain ⟨y,w,hg,hw,hy⟩ := h v hv
  let J := fun j => R (y j) ∘ ctx v
  have hf := he J (E.H ∘ ctx v) w fun j hj' => near_match hb hc hs hl
    (fun i => ((hy j hj').2 i).1) hg (fun i => ((hy j hj').2 i).2.1)
    (fun i => ((hy j hj').2 i).2.2.1) (fun i => ((hy j hj').2 i).2.2.2)
  refine ⟨_,hf,?_⟩
  intro Z hZ i _ j hj' hh
  have hj'' := mem_Icc.mpr ⟨(mem_Icc.mp hj').1, (mem_Icc.mp hj').2.trans hj⟩
  have hlt : score (E.H ∘ ctx v) j Z - 124*log (1+clock l n) ≤
      score (J j) j (Z + (fun i => data (w i))) - cycleTime m j - searchPenalty j :=
    le_of_not_gt fun h' => hZ ⟨j,hj'',h'⟩
  refine Set.mem_iUnion₂.mpr ⟨j,hj'',Set.mem_iUnion₂.mpr ⟨y j,(hy j hj'').1,?_,?_⟩⟩
  · intro u
    have hu := ((hy j hj'').2 u).1
    exact ⟨hu.toWeightOK, by
      have hv' : 0 ≤ ‖(w u).s‖ + ‖R (y j) (ctx v u) (w u).s‖ +
          ‖(R (y j) (ctx v u)^2) (w u).s‖ := by positivity
      exact (le_add_of_nonneg_left hv').trans hu.size⟩
  · change cycleTime m j + _ ≤ score (J j) j (Z + means E.model (lat v))
    rw [hw]
    have hpos : 0 ≤ searchPenalty j := by unfold searchPenalty; positivity
    linarith only [ht,hh,hlt,hpos]

def TestReady (m n p : ℕ) (C b l α η K ξ : ℝ) : Prop :=
  Rare m n p b l ∧ Comparison m n p C l ξ ∧
    1 ≤ log n ∧ 1 ≤ clock l n ∧
    lowerSplit α (clock l n) ≤ last l n ∧
    124 * log (1+clock l n) ≤ η * sigma m (clock l n) ∧
    K * sigma m (clock l n) ≤ clock l n

theorem test_ready (hm : m = 2*d) (hm' : 0 < m) (hb : 1 ≤ b) (hc : b^2 ≤ C)
    (hl : Tendsto levels atTop (𝓝 1)) (hα : 0 < α) (hα' : α < 1)
    (hη : 0 < η) (K : ℝ) (hξ : 0 < ξ) :
    ∀ᶠ n in atTop, ∀ p, Side n p b → TestReady m n p C b (levels n) α η K ξ := by
  have ht := clock_inf hl
  have hd := (log_small ht hm').const_mul 124
  rw [mul_zero] at hd
  filter_upwards [rare_ready m hb hl,comparison_ready hm (by nlinarith : 1 ≤ C) hl hξ,
    log_inf.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop 1),
    lower_split_range ht hα hα',hd.eventually_le_const hη,sigma_small m K ht]
    with n hr hh hn hT hj he hs
  intro p hp
  refine ⟨hr p hp,hh p hp.hp,hn,hT,hj.2.le,?_,hs.1.trans hs.2⟩
  apply (div_le_iff₀ (sigma_pos hm' (zero_lt_one.trans_le hT))).mp
  rw [mul_div_assoc]
  exact he

theorem detection_of_selected [Fintype G] [MeasurableSingletonClass G]
    [IsProbabilityMeasure q] (hm : m = 2*d) (hb : 1 ≤ b) (hc : b^2 ≤ C)
    (hs : Side n p b) (hη : 0 < η) (ht : TestReady m n p C b l α η K ξ)
    {D : ℝ} (hD : 0 ≤ D) (hL : ∀ j, ((L j).card : ℝ) ≤ D * exp (d * s j))
    (h : ∀ᵐ x ∂μ, Selected (P x) R L m b C l) :
    Detection μ q P m l α η K (coeff m D) ξ := by
  obtain ⟨hr,he,hl,hT,hj,ht,hK⟩ := ht
  refine ⟨fun i => trigger m p R L b (last l n) ((left η i - η) * sigma m (clock l n)),
    fun _ _ => trigger_meas _ _ _ _ _ _ _,?_,
    h.mono fun _ hx => selected_detects hx hb hc hs hl he hj ht⟩
  intro i hi
  obtain ⟨h1,h2⟩ := left_range hη hi
  exact trigger_bound hr hm hT hD hL (by linarith : 0 ≤ left η i-η)
    ((mul_le_mul_of_nonneg_right (by linarith : left η i-η ≤ K) (sqrt_nonneg _)).trans hK) R

end GraphClustering.Early
end
