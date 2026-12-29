module

public import FewEvent
public import FewLast

/-! Conditional and unconditional exclusion under the product sampling law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X] {P : Experiment G X n p}
variable {B : ℝ} {t : Probe.Design b B} {κ : ℕ → ℝ}


theorem add_exclusion {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set U} {E : Set (U × V)} {a : ℝ} (hD : MeasurableSet D)
    (hE : MeasurableSet E) (hξ : 0 ≤ ξ) (ha : 0 ≤ a)
    (hr : ENNReal.ofReal (1-ξ) ≤ μ D)
    (hc : ∀ u ∈ D, ν (Prod.mk u ⁻¹' Eᶜ) ≤ ENNReal.ofReal a) :
    (μ.prod ν) Eᶜ ≤ ENNReal.ofReal (ξ+a) := by
  have hd : μ Dᶜ ≤ ENNReal.ofReal ξ := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hξ,← measureReal_def,
      measureReal_compl hD]
    have hr' : 1 - ξ ≤ μ.real D := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hr
    simpa using (show 1 - μ.real D ≤ ξ by linarith)
  rw [Measure.prod_apply hE.compl,ENNReal.ofReal_add hξ ha]
  calc
    _ ≤ ∫⁻ u, Dᶜ.indicator (1 : U → ℝ≥0∞) u + ENNReal.ofReal a ∂μ := by
      apply lintegral_mono
      intro u
      by_cases hu : u ∈ D
      · exact (hc u hu).trans le_add_self
      · simp only [Set.indicator_of_mem (show u ∈ Dᶜ from hu),Pi.one_apply]
        exact prob_le_one.trans le_self_add
    _ ≤ _ := by
      rw [lintegral_add_right _ measurable_const,lintegral_indicator_one hD.compl]
      simpa using add_le_add_left hd (ENNReal.ofReal a)

def lost (m n : ℕ) (t : Probe.Design b B) (ξ : ℝ) :=
  2*ξ + testCost t m * ((n:ℝ)^2)⁻¹

theorem lost_limit (m : ℕ) (t : Probe.Design b B) (ξ : ℝ) :
    Tendsto (fun n => lost m n t ξ) atTop (𝓝 (2*ξ)) := by
  simpa [lost] using (inv_square.const_mul (testCost t m)).const_add (2*ξ)

def Weights (P : Experiment G X n p) (b : ℝ) :=
  ∀ u ∈ P.gate, Controlled b (P.H u.1)

theorem conditional_loss (h : P.Kept m t l A ξ) (hs : Probe.Side n p b)
    (hw : Weights P b) (he : Excludes m d n b l L ξ) (hξ : 0 < ξ)
    (v : Fin m → G × X) (hv : v ∈ initialSet P.gate m) :
    standard m n p (Prod.mk v ⁻¹' (event P m t l A (shellBarrier m d L))ᶜ) ≤
      ENNReal.ofReal (ξ + testCost t m * ((n:ℝ)^2)⁻¹) := by
  have h0 := t.prefactor_pos
  have hn : 0 ≤ testCost t m * ((n:ℝ)^2)⁻¹ := by unfold testCost; positivity
  let D := {Z : ArrayData m n p | ∃ j ∈ Icc 1 (last l n),
    shellBarrier m d L j < Replicate.score (P.H ∘ ctx v) j Z}
  have hd : standard m n p D ≤ ENNReal.ofReal ξ :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hξ.le).mpr
      (he p hs _ (fun i => hw (v i) (hv i (Set.mem_univ _))))
  rw [ENNReal.ofReal_add hξ.le hn]
  refine le_trans (measure_mono ?_)
    ((measure_union_le D (P.failed t A v)).trans (add_le_add hd (h.tests v hv).2))
  intro Z hZ
  by_cases hclear : Clear t (testScale A n) (P.H ∘ ctx v) (P.model.w ∘ lat v) Z
  · left
    by_contra hn'
    exact hZ ⟨hv,hclear,fun j hj => le_of_not_gt fun hh => hn' ⟨j,hj,hh⟩⟩
  · exact Or.inr hclear

theorem loss [Fintype G] [MeasurableSingletonClass G]
    (h : P.Kept m t l A ξ) (hs : Probe.Side n p b)
    (hw : Weights P b) (he : Excludes m d n b l L ξ) (hξ : 0 < ξ) :
    sampling P m (event P m t l A (shellBarrier m d L))ᶜ ≤ ENNReal.ofReal (lost m n t ξ) := by
  have := h.initial.prob
  have h0 := t.prefactor_pos
  have hm : MeasurableSet (initialSet P.gate m) := MeasurableSet.univ_pi fun _ => h.initial.measurable
  rw [lost,two_mul,add_assoc]
  exact add_exclusion hm (mevent h _) hξ.le (by unfold testCost; positivity)
    h.retained (conditional_loss h hs hw he hξ)

end GraphClustering.Few
end
