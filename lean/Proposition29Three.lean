module

public import ReplicateExperiment
public import ReplicateGroupForms

/-! Proposition 29 in the balanced three-group model at the boundary. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {b d A c₀ W ε η : ℝ} {r : Three.Rows n} {θ ϕ : Three.Law}

def groupExperiment (r : Three.Rows n) (θ : Three.Law) (ε : ℝ) (p : ℕ) :
    Experiment Unit (E p × E n) n p where
  context := nullContext
  model := groups r θ (Three.margin ε) p
  source := groupSource p n
  gate := groupEvent r θ (Three.margin ε) p
  H := groupH r θ

def groupBound (d ε : ℝ) := 2*(12*Three.margin ε) + 2*Three.constant d (Three.margin ε)

theorem group_error {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hc : 0 < Three.constant d (Three.margin ε)) (hn : 0 < n) :
    0 ≤ groupBound d ε ∧ groupError d ε n ≤ groupBound d ε * Path.scale n := by
  have := Three.margin_positive hε hε'
  have h : 0 ≤ groupBound d ε := by unfold groupBound; positivity
  refine ⟨h,le_trans ?_ (mul_le_mul_of_nonneg_left (scale_floor hn) h)⟩
  unfold groupBound groupError
  exact le_of_eq (by ring)

theorem critical_one (hc : 0 ≤ c₀) : Critical (fun _ => 1) c₀ := by
  refine ⟨tendsto_const_nhds,?_⟩
  filter_upwards [log_inf.eventually (eventually_ge_atTop 0)] with n hn
  simpa only [sub_self,max_self,zero_pow (by decide : 3 ≠ 0),mul_zero] using mul_nonneg hc hn


variable {t : Design b (probeTolerance (1/4))} [NeZero m]

theorem group_keep (h : Three.Guarantee r θ d (η/m) p) (he : 0 < η) (he' : η < 1)
    (ht : TestGuarantee t) (ha : LargeA t m A) (hs : Side n p b) (hl : 1 ≤ log n)
    (hd : Three.constant d (Three.margin (η/m))/√n ≤ 1/2) :
    Experiment.Kept (groupExperiment r θ (η/m) p) m t 1 A η := by
  refine keep (P := groupExperiment r θ (η/m) p)
    (by change IsProbabilityMeasure nullContext; infer_instance)
    he he' (initial28 h) ?_ 1 ha ht hs hl
  intro o x hx
  exact ⟨group_weight r θ o,(radial_bounds (h.forms x.1 x.2 hx).1 hd).2.2⟩

theorem group_conclude (h : Three.Guarantee r θ d ε p) (h' : Three.Guarantee r ϕ d ε p)
    (ht : TestGuarantee t) (hb : 44 ≤ b)
    (hs : Ready t m n p 1 A c₀ (Three.constant d (Three.margin ε)) (groupError d ε n) W)
    (hd : Three.constant d (Three.margin ε)/√n ≤ 1/2) :
    Conclusion (groupExperiment r θ ε p) (groupExperiment r ϕ ε p) t m
      1 (Three.gap θ ϕ) (1/4) (Three.constant d (Three.margin ε)) A c₀ W :=
  conclude (P := groupExperiment r θ ε p) (Q := groupExperiment r ϕ ε p) ht
    (by change IsProbabilityMeasure nullContext; infer_instance) rfl hs (single28 (h.pairs ϕ))
    (group_forms h h' hb hd)

/-- The lower threshold on A is fixed before the excess parameter and
retention tolerance. The same restriction for θ works with every ϕ. -/
theorem proposition29_three (m : ℕ) [NeZero m] (hd : 1 ≤ d) :
    ∃ t : Design (max 44 d) (probeTolerance (1/4)), TestGuarantee t ∧
    ∀ᶠ A in atTop, ∀ c₀, 0 < c₀ → c₀ ≤ 1 → ∀ η : ℝ, 0 < η → η < 1 →
      ∀ W : ℝ, 0 < W →
      let ε := η/m
      let C := Three.constant d (Three.margin ε)
      0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p d → ∀ r : Three.Rows n,
        (∀ θ, Three.Guarantee r θ d ε p ∧
          Experiment.Kept (groupExperiment r θ ε p) m t 1 A η) ∧
        (∀ θ ϕ, Conclusion (groupExperiment r θ ε p) (groupExperiment r ϕ ε p)
          t m 1 (Three.gap θ ϕ) (1/4) C A c₀ W) := by
  have hb : 44 ≤ max 44 d := le_max_left _ _
  obtain ⟨t,ht⟩ := corollary27_exists (by linarith : 2 ≤ max 44 d)
    (probeTolerance_pos (by norm_num : (0:ℝ) < 1/4))
  refine ⟨t,ht,?_⟩
  filter_upwards [large_A t m] with A ha
  intro c₀ hc hc' η hη hη' W hW ε C
  obtain ⟨he,he'⟩ := per_law (m := m) hη hη'
  obtain ⟨hC,N,hN⟩ := Three.lemma28 hd he he'
  have hE := (group_error he he' hC (by decide : 0 < 1)).1
  have hR := ready_event ha (critical_one hc.le) hc hc' (by linarith) hC
    (by norm_num) hE hW
  refine ⟨hC,?_⟩
  filter_upwards [hR,eventually_ge_atTop N,direction_half C] with n hr hn hu
  intro p hp r
  have hs := Side.mono hp (le_max_right 44 d)
  have hh := hr p hs _ (group_error he he' hC hp.hn).2
  have hg := hN hn hp r
  exact ⟨fun θ => ⟨hg θ,group_keep (hg θ) hη hη' ht ha hs hh.log hu⟩,
    fun θ ϕ => group_conclude (hg θ) (hg ϕ) ht hb hh hu⟩


end GraphClustering.Replicate
end
