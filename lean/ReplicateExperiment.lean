module

public import ReplicateUniform
public import ReplicateInitial

/-! Sampling experiment, observation density and conditional retained probability for Proposition 29. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X] [Fintype G] [MeasurableSingletonClass G]
variable {l Δ A b B c C W e η c₀ : ℝ} {t : Design b B}

structure Experiment (G X : Type) [MeasurableSpace G] [MeasurableSpace X] (n p : ℕ) where
  context : Measure G
  model : Model G X n p
  source : Measure (G × X)
  gate : Set (G × X)
  H : G → Op n

namespace Experiment

variable {P Q : Experiment G X n p}

def cut (P : Experiment G X n p) (t : Design b B) (l A : ℝ) (κ : ℕ → ℝ) : Cut G X m n p :=
  restrict t (testScale A n) P.model P.H (last l n) κ

def likelihood (P : Experiment G X n p) (t : Design b B) (l A : ℝ) (κ : ℕ → ℝ) :
    View G m n p → ℝ≥0∞ :=
  density P.model (P.cut t l A κ)

def moment (P Q : Experiment G X n p) (m : ℕ) (t : Design b B) (l A : ℝ) (κ κ' : ℕ → ℝ) :=
  ∫⁻ r, P.likelihood t l A κ r * Q.likelihood t l A κ' r ∂reference P.context m n p

def failed (P : Experiment G X n p) (t : Design b B) (A : ℝ) (v : Fin m → G × X) :=
  {Z : ArrayData m n p | ¬Clear t (testScale A n) (P.H ∘ ctx v) (P.model.w ∘ lat v) Z}

structure Kept (P : Experiment G X n p) (m : ℕ) (t : Design b B) (l A η : ℝ) : Prop where
  reference_prob : IsProbabilityMeasure P.context
  initial : Initial P.context P.model P.source P.gate (η/m)
  retained : ENNReal.ofReal (1-η) ≤ iid m P.source (initialSet P.gate m)
  tests : ∀ v ∈ initialSet P.gate m, MeasurableSet (P.failed t A v) ∧
    standard m n p (P.failed t A v) ≤ ENNReal.ofReal (testCost t m * ((n:ℝ)^2)⁻¹)
  measurable : ∀ κ, Measurable (P.likelihood t l A κ (m := m))
  marginal : ∀ κ, ∀ F : View G m n p → ℝ≥0∞, Measurable F →
    (∫⁻ r, P.likelihood t l A κ r * F r ∂reference P.context m n p) =
    ∫⁻ v in initialSet P.gate m, latentTest P.model (P.cut t l A κ) F v ∂iid m P.source

end Experiment

theorem per_law [NeZero m] (hη : 0 < η) (hη' : η < 1) :
    0 < η/m ∧ η/m < 1 :=
  ⟨div_pos hη (by exact_mod_cast NeZero.pos m),(div_le_self hη.le (by exact_mod_cast (NeZero.one_le : 1 ≤ m))).trans_lt hη'⟩


variable {P Q : Experiment G X n p} [NeZero m]

theorem keep (hq : IsProbabilityMeasure P.context) (hη : 0 < η) (hη' : η < 1)
    (hi : Initial P.context P.model P.source P.gate (η/m))
    (hH : ∀ o x, (o,x) ∈ P.gate → WeightOK (P.H o) ∧ P.model.w x ≠ 0)
    (l : ℝ) (ha : LargeA t m A) (ht : TestGuarantee t) (hs : Side n p b) (hl : 1 ≤ log n) :
    Experiment.Kept P m t l A η := by
  refine ⟨hq,hi,?_,?_,fun κ => mdensity _ (good_restrict _ _ _ _ _ _),
    fun κ _ hF => hi.observation (good_restrict _ _ _ _ _ _) hF⟩
  · have he := hi.mass_iid (per_law (m := m) hη hη').2.le m
    rwa [mul_div_cancel₀ _ (by exact_mod_cast (NeZero.ne m))] at he
  intro v hv
  have hh (i : Fin m) := hH (v i).1 (v i).2 (hv i (Set.mem_univ _))
  refine ⟨?_,test_failure ha ht hs hl (H := P.H ∘ ctx v) (w := P.model.w ∘ lat v)
    (fun i => (hh i).1) (fun i => (hh i).2)⟩
  exact (clear_meas (measurable_const (a := P.model.w ∘ lat v))
    measurable_id t (testScale A n) (P.H ∘ ctx v)).compl

def Conclusion (P Q : Experiment G X n p) (t : Design b B)
    (m : ℕ) (l Δ c C A c₀ W : ℝ) :=
  Q.context = P.context ∧ ∀ κ, Cutoffs l n W κ → ∀ κ',
    Estimates (P.moment Q m t l A κ κ') m n (last l n) Δ (clock l n) κ
      (shellConst m C (decayRate b c)) (fineConst t m C c (volumeConst b A))
      (surcharge m n b A c₀ l)

theorem conclude {t : Design b (probeTolerance c)} (ht : TestGuarantee t)
    (hq : IsProbabilityMeasure P.context) (he : Q.context = P.context)
    (h : Ready t m n p l A c₀ C e W)
    (s : Single P.context P.model Q.model l Δ C c) {a : X → Spike n p}
    (hf : Forms P.model Q.model P.H a b l Δ e) :
    Conclusion P Q t m l Δ c C A c₀ W := by
  refine ⟨he,fun κ hκ κ' => ?_⟩
  exact estimates s hf (h.scores κ hκ) h.cases ht
    (good_restrict t (testScale A n) Q.model Q.H (last l n) κ')
    (bounded_restrict t (testScale A n) Q.model Q.H (last l n) κ')

theorem direction_half (C : ℝ) : ∀ᶠ n : ℕ in atTop, C/√n ≤ 1/2 := by
  filter_upwards [direction_small C,eventually_gt_atTop 0] with n h hn
  linarith only [h,scale_upper hn]


end GraphClustering.Replicate
end
