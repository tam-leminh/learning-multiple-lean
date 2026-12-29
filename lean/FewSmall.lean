module

public import FewJoint
public import IntervalFamily

/-! Lemma 9, finite-sample conclusion with the original joint sampling event. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ G X : Type} [MeasurableSpace Θ] [MeasurableSpace G] [MeasurableSpace X]
variable [Fintype G] [MeasurableSingletonClass G] {P : Θ → Experiment G X n p}
variable {q : Measure G} {μ : Measure Θ} {c : Θ → ℝ} {gap : Θ → Θ → ℝ}
variable {t : Probe.Design b (probeTolerance r)} {e : ℝ}


/-- One event for all partitions of a given width. The second moments
use the density of the unnormalized, restricted observation law. -/
structure Small (μ : Measure Θ) (q : Measure G) (P : Θ → Experiment G X n p)
    (c : Θ → ℝ) (m : ℕ) (t : Probe.Design b (probeTolerance r)) (l A : ℝ) (κ : ℕ → ℝ)
    (e a u : ℝ) : Prop where
  process : Process P
  reference_prob : IsProbabilityMeasure (reference q m n p)
  event_meas : MeasurableSet {z : Θ × Draw G X m n p | z.2 ∈ event (P z.1) m t l A κ}
  loss_meas : Measurable fun x => sampling (P x) m (event (P x) m t l A κ)ᶜ
  excluded : (∫⁻ x, sampling (P x) m (event (P x) m t l A κ)ᶜ ∂μ) ≤ ENNReal.ofReal a
  density_meas : Measurable (Function.uncurry (full P m t l A κ))
  density : ∀ᵐ x ∂μ, ((sampling (P x) m).restrict (event (P x) m t l A κ)).map (observe (P x)) =
      (reference q m n p).withDensity (full P m t l A κ x)
  moments : ∀ (ι : Type) (B : IntervalPartition ι e),
    total (reference q m n p) (B.likelihood μ c (Function.uncurry (full P m t l A κ))) ≤
      ENNReal.ofReal u

theorem small [IsProbabilityMeasure μ] [IsProbabilityMeasure q]
    (h : Valid μ q P c gap m d t l V A ξ C (1+slope m d) c₀)
    (hw : ∀ᵐ x ∂μ, Weights (P x) b) (hp : Process P) (hs : Probe.Side n p b)
    (hmd : m < 2*d) (hξ : 0 < ξ) (hL : 1 ≤ L) (ht : L ≤ clock l n)
    (hh : Excludes m d n b l L ξ) (he : 0 < e) (he' : e ≤ 1) :
    Small μ q P c m t l A (shellBarrier m d L) e (lost m n t ξ)
      (upper t m n d V A C l c₀ e (shellBarrier m d L)) := by
  let κ := shellBarrier m d L
  have hm : Measurable (Function.uncurry (full P m t l A κ)) := hp.mfull m t l A κ
  refine ⟨hp,inferInstance,hp.mevent m t l A κ,hp.mloss m t l A κ,?_,hm,?_,?_⟩
  · refine le_trans (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (lost m n t ξ)) ?_)
      (by simp)
    filter_upwards [h.family.laws,hw] with x hx hx'
    exact loss hx.2 hs hx' hh hξ
  · filter_upwards [h.family.laws] with x hx
    rw [← hx.1]
    exact event_density hx.2 κ
  intro ι B
  exact h.family.integrate h.size h.prior he he' (by simp [shellBarrier])
    (barriers hmd hL ht)
    (dominated_likelihood hm (Eventually.of_forall fun _ => Eventually.of_forall fun _ => le_rfl) c B)

end GraphClustering.Few
end
