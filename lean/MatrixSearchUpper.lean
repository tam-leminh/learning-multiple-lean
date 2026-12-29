module

public import MatrixSearchSetup
public import MatrixSearchGeneralLimit

/-! Lemma 7(ii) with arbitrary deterministic lists and the actual observation law.
The probability supremum also ranges over dimensions, row assignments and compatible lists. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit GraphClustering.Replicate GraphClustering.Three GraphClustering.MatrixGeo GraphClustering.MatrixInputs GraphClustering.Inference
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch

variable {m n p : ℕ} {C b α δ : ℝ} {known : Bool} {v : ℝ} {θ : Law}
variable {r : Rows n} {L : ℕ → Finset Law}

def error (r : Rows n) (θ : Law) (L : ℕ → Finset Law) (t : ℝ) : Set (View Unit m n p) :=
  {y | t < |estimate r L y - θ.target|}

theorem measurable_error (r : Rows n) (θ : Law) (L : ℕ → Finset Law) (t : ℝ) :
    MeasurableSet (error (m := m) (p := p) r θ L t) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((measurable_estimate r L).sub measurable_const))

def listRisk (known : Bool) (m : ℕ) (b C : ℝ) (n : ℕ) (t : ℝ) :=
  ⨆ p, ⨆ _ : Probe.Side n p b, ⨆ r : Rows n, ⨆ v : ℝ, ⨆ L : ℕ → Finset Law,
    ⨆ _ : Lists known v n C L, ⨆ θ : Law, ⨆ _ : Admissible known v θ,
      groupView r θ m p (error r θ L t)

theorem listRisk_antitone (known : Bool) (m : ℕ) (b C : ℝ) (n : ℕ) :
    Antitone (listRisk known m b C n) := by
  intro t u h
  exact iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
      measure_mono fun _ hy => lt_of_le_of_lt h hy

theorem error_le_listRisk (m : ℕ) (hs : Probe.Side n p b) (r : Rows n)
    (hL : Lists known v n C L) (ha : Admissible known v θ) (t : ℝ) :
    groupView r θ m p (error r θ L t) ≤ listRisk known m b C n t :=
  le_iSup_of_le p (le_iSup_of_le hs (le_iSup_of_le r (le_iSup_of_le v (le_iSup_of_le L
    (le_iSup_of_le hL (le_iSup_of_le θ (le_iSup_of_le ha le_rfl)))))))

theorem minimum_pos (known : Bool) : 0 < 2 * dimension known := by
  cases known <;> decide

theorem listRisk_eventually (hm : m = 2 * dimension known) (hb : 1 ≤ b)
    (C : ℝ) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, listRisk known m b C n (exp (-α * (log n/6))) ≤
      ENNReal.ofReal ((2 / π) * arcsin √α + δ) := by
  have hm' : 0 < m := hm.symm ▸ minimum_pos known
  have he := General.search_bound hm' hm (levels := fun _ => 1) tendsto_const_nhds
    (constant_one m b) (le_max_left 2 C) (by norm_num : (0:ℝ) < 24)
    hα hα' (half_pos hδ)
  have hc := General.cost_plus_arc (cost_zero m hb) α hδ
  filter_upwards [he, hc, eventually_size] with n hn hcost hsize
  refine iSup_le fun p => iSup_le fun hs => iSup_le fun r => iSup_le fun v =>
    iSup_le fun L => iSup_le fun hL => iSup_le fun θ => iSup_le fun ha => ?_
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  apply le_trans _ hcost
  apply valid_transfer r θ hb hs hsize.log le_rfl (measurable_error r θ L _)
  intro x hx
  have h := hn (plan r θ L x) θ (verified hsize (hL.mono (le_max_right 2 C)) ha hx)
    (detects r θ L x α _)
  rw [clock_exact hs.hn, error_eq, measureReal_def] at h
  exact ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (raw m n p) _)).mpr h).le

/-- Lemma 7(ii). The search is fixed independently of α. -/
theorem lemma7_ii (hm : m = 2 * dimension known) (hb : 1 ≤ b)
    (C : ℝ) (hα : 0 < α) (hα' : α < 1) :
    limsup (fun n : ℕ => listRisk known m b C n (exp (-α * (log n/6)))) atTop ≤
      ENNReal.ofReal ((2 / π) * arcsin √α) :=
  General.limsup_arc (α := α) fun _ hδ => listRisk_eventually hm hb C hα hα' hδ

theorem list_consistency (hm : m = 2 * dimension known) (hb : 1 ≤ b)
    (C : ℝ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => listRisk known m b C n t) atTop (𝓝 0) := by
  have hT : Tendsto (fun n : ℕ => log n / 6) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
      (by norm_num : (0:ℝ) < 6)
  exact General.uniform_consistency hT (listRisk_antitone known m b C)
    (fun _ hα hα' => lemma7_ii hm hb C hα hα') ht

end GraphClustering.MatrixSearch
end
