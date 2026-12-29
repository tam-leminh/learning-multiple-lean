module

public import MatrixInputs
public import MatrixSearchGeneralBound
public import CycleScaleGeometry

/-! The search and geometric assumptions of Lemma 7(ii). The score uses only the
observed matrix array, the known row groups and the candidate law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit GraphClustering.Replicate GraphClustering.Three GraphClustering.MatrixGeo GraphClustering.MatrixInputs GraphClustering.Inference
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch

variable {m n p : ℕ} {C b α δ : ℝ} {known : Bool} {v : ℝ} {θ : Law}
variable {r : Rows n} {L : ℕ → Finset Law}

structure Lists (known : Bool) (v : ℝ) (n : ℕ) (C : ℝ) (L : ℕ → Finset Law) : Prop where
  legal : ∀ j ∈ Icc 1 (searchHorizon n), ∀ g ∈ L j, Admissible known v g
  cover : ∀ θ, Admissible known v θ → ∀ j ∈ Icc 1 (searchHorizon n),
    ∃ g ∈ L j, gap θ g ≤ C / (2:ℝ)^j
  count : ∀ θ, Admissible known v θ → ∀ j ∈ Icc 1 (searchHorizon n),
    ∀ R : ℝ, 1 / (2:ℝ)^j ≤ R →
      (((L j).filter fun g => gap θ g ≤ R).card : ℝ) ≤
        C * (R / (1 / (2:ℝ)^j)) ^ dimension known

theorem Lists.mono {D : ℝ} (h : Lists known v n C L) (hC : C ≤ D) :
    Lists known v n D L := by
  refine ⟨h.legal, ?_, ?_⟩
  · intro θ ha j hj
    obtain ⟨g, hg, hd⟩ := h.cover θ ha j hj
    exact ⟨g, hg, hd.trans (div_le_div_of_nonneg_right hC (by positivity))⟩
  · intro θ ha j hj R hR
    have hp : 0 < R := lt_of_lt_of_le (by positivity) hR
    exact (h.count θ ha j hj R hR).trans (mul_le_mul_of_nonneg_right hC (by positivity))

def nets (known : Bool) (v : ℝ) := fun j => net known v (MatrixGeo.spacing j)

theorem nets_unknown (v w : ℝ) : nets false v = nets false w := rfl

theorem deterministic_lists (known : Bool) (v : ℝ) (n : ℕ) :
    Lists known v n 10000 (nets known v) := by
  refine ⟨fun _ _ _ hg => net_admissible hg, ?_, ?_⟩
  · intro θ ha j _
    obtain ⟨g, hg, hd⟩ := net_cover (MatrixGeo.spacing_pos j) ha
    unfold MatrixGeo.spacing at hd
    exact ⟨g, hg, hd.le.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))⟩
  · exact fun θ _ j _ _ hR => net_count known v (MatrixGeo.spacing_pos j) hR θ

def estimate (r : Rows n) (L : ℕ → Finset Law) (y : View Unit m n p) : ℝ :=
  General.answer m (searchHorizon n) L
    (fun j g => candidateScore r g j) (fun _ g _ => g.target) y

theorem measurable_estimate (r : Rows n) (L : ℕ → Finset Law) :
    Measurable (estimate (m := m) (p := p) r L) :=
  General.measurable_answer _ _ _ (fun j g => measurable_candidateScore r g j)
    (fun _ _ => measurable_const)

def plan (r : Rows n) (θ : Law) (L : ℕ → Finset Law) (x : Sources m n p) :
    General.Setup Law (View Unit m n p) m n p where
  entries := L
  score j g := candidateScore r g j
  report _ g _ := g.target
  observe := MatrixInputs.observe r θ x
  dist _ g := gap θ g
  overlap _ g := dot θ.f g.f
  truth := θ.target
  G _ := weight r θ
  A _ g := inputs r θ g x

theorem detects (r : Rows n) (θ : Law) (L : ℕ → Finset Law)
    (x : Sources m n p) (α T : ℝ) : (plan r θ L x).detects 24 α T := by
  intro z j hj g hg he
  change exp (-α*T) < |g.target - θ.target| at he
  rw [abs_sub_comm] at he
  exact he.trans_le (target_lipschitz θ g)

theorem error_eq (r : Rows n) (θ : Law) (L : ℕ → Finset Law)
    (x : Sources m n p) (t : ℝ) :
    (plan r θ L x).error t =
      MatrixInputs.observe r θ x ⁻¹' {y | t < |estimate r L y - θ.target|} := rfl

theorem distance_le (θ g : Law) : gap θ g ≤ 2 := by
  nlinarith [dot_gap θ g, (gap_bound θ g).1]

def tolerance (n : ℕ) : ℝ := 5 * Path.scale n

structure Size (n : ℕ) : Prop where
  log : 1 ≤ Real.log n
  horizon : last 1 n ≤ searchHorizon n
  tolerance : MatrixSearch.tolerance n ≤ 1/6
  cutoff : ∀ j ≤ searchHorizon n, (4:ℝ)^j * MatrixSearch.tolerance n ≤ 1

theorem clock_exact (hn : 0 < n) : clock 1 n = log n / 6 :=
  clock_fine hn (by rw [sub_self]; exact (scale_pos hn).le)

theorem eventually_size : ∀ᶠ n : ℕ in atTop, Size n := by
  have ht := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  have hu : Tendsto tolerance atTop (𝓝 0) := by
    unfold tolerance
    simpa using Path.scale_tendsto_zero.const_mul 5
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    hu.eventually_le_const (by norm_num : (0:ℝ) < 1/6),
    ScaleData.cutoff_tests ht (by norm_num : (0:ℝ) ≤ 5),
    eventually_gt_atTop 0] with n h1 h2 h3 hn
  have hlog : 1 ≤ log n := by linarith [clock_bound hn 1]
  refine ⟨hlog, last_search hn h1, h2, ?_⟩
  intro j hj
  have hp : 0 ≤ tolerance n := mul_nonneg (by norm_num) (scale_pos hn).le
  have hcut := h3 j (tolerance n) 1 hj hp
    (by rw [sub_self, max_self, add_zero, neg_div]; exact le_mul_of_one_le_right hp hlog)
    (by rw [sub_self]; positivity)
  simpa only [sub_self, max_self, add_zero] using hcut.1

theorem verified (hsize : Size n) (hL : Lists known v n C L)
    (ha : Admissible known v θ) {K : ℝ} {x : Sources m n p}
    (hx : MatrixInputs.Valid r x K) :
    General.Verified (plan r θ L x) (dimension known) (last 1 n) C K 1 (tolerance n) := by
  refine ⟨hsize.horizon, ?_, hL.count θ ha, hx.aspect, fun _ => weight_symm _ _,
    fun _ => weight_two _ _, ?_, mul_nonneg (by norm_num) (scale_pos hx.positive.1).le,
    ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hL.cover θ ha j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans hsize.horizon⟩)
  · exact fun _ => (weight_four r θ).trans (mul_le_mul_of_nonneg_right hx.lower (by positivity))
  · intro j hj
    rw [sub_self, max_self, add_zero]
    exact hsize.cutoff j (mem_Icc.mp hj).2
  · intro j hj
    rw [sub_self, abs_zero, add_zero]
    exact hsize.cutoff j ((mem_Icc.mp hj).2.trans hsize.horizon)
  · intro j _ g _
    exact ⟨gap_nonneg θ g, distance_le θ g, (gap_bound θ g).1,
      by rw [one_mul]; exact hsize.tolerance.trans (hx.overlap θ g).1, dot_gap θ g⟩
  · intro j _ g _
    exact ⟨funext (candidateScore_eq r θ g x j), fun _ => rfl, hx.profile θ g,
      fun h _ i => hx.pairs θ g (4^j) (4^h) i⟩

end GraphClustering.MatrixSearch
end
