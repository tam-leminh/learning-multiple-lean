module

public import FewProcess

/-! Joint events, observations and the restricted observation law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ Ω G X : Type} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable [MeasurableSpace G] [MeasurableSpace X] {P : Θ → Experiment G X n p}
variable {B : ℝ} {t : Probe.Design b B} {κ : ℕ → ℝ}
variable {θ : Ω → Θ} {g : Ω → Fin m → G} {v : Ω → Fin m → X} {Y : Ω → ArrayData m n p}


theorem Process.mevent [Fintype G] [MeasurableSingletonClass G]
    (h : Process P) (m : ℕ) (t : Design b B) (l A : ℝ) (κ : ℕ → ℝ) :
    MeasurableSet {u : Θ × Draw G X m n p | u.2 ∈ event (P u.1) m t l A κ} := by
  have hg := mcount (fun x : Θ => fun v : G × X => v ∈ (P x).gate)
    (fun o => measurableSet_setOfPred.mp (h.gate o))
  have hi : MeasurableSet {u : Θ × Draw G X m n p | u.2.1 ∈ initialSet (P u.1).gate m} := by
    simp only [initialSet,Set.mem_univ_pi,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_setOfPred.mpr
      (hg.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd.fst)))
  let F := fun x : Θ => fun v : (Fin m → G) × (Fin m → X) × ArrayData m n p =>
    Pass t (testScale A n) (P x).model (P x).H (last l n) κ v.1 v.2.1 v.2.2
  have hh : Measurable fun u : Θ × (Fin m → G) × (Fin m → X) × ArrayData m n p =>
      F u.1 u.2 := by
    refine mcount F fun g => ?_
    exact measurableSet_setOfPred.mp (h.mpass (t := t) (l := l) (A := A) (κ := κ)
      measurable_fst measurable_snd.fst measurable_snd.snd g)
  have hf : Measurable fun u : Θ × Draw G X m n p =>
      (u.1,ctx u.2.1,lat u.2.1,u.2.2) :=
    measurable_fst.prodMk ((mctx.comp measurable_snd.fst).prodMk
      ((mlat.comp measurable_snd.fst).prodMk measurable_snd.snd))
  exact hi.inter (measurableSet_setOfPred.mpr (hh.comp hf))

theorem event_density [Fintype G] [MeasurableSingletonClass G]
    {S : Experiment G X n p} (h : S.Kept m t l A ξ) (κ : ℕ → ℝ) :
    ((sampling S m).restrict (event S m t l A κ)).map (observe S) =
      (reference S.context m n p).withDensity (S.likelihood t l A κ) := by
  ext D hD
  rw [Measure.map_apply mobserve hD,withDensity_apply _ hD,← lintegral_indicator hD,
    ← lintegral_indicator_one (mobserve hD)]
  refine Eq.trans (event_marginal h κ (D.indicator 1)
    (measurable_one.indicator hD)).symm ?_
  exact lintegral_congr fun x => by simp [Set.indicator]

theorem Process.mloss [Fintype G] [MeasurableSingletonClass G]
    (h : Process P) (m : ℕ) (t : Design b B) (l A : ℝ) (κ : ℕ → ℝ) :
    Measurable fun x => sampling (P x) m (event (P x) m t l A κ)ᶜ := by
  let S := {u : Θ × Draw G X m n p | u.2 ∈ event (P u.1) m t l A κ}
  have hm : MeasurableSet S := h.mevent m t l A κ
  have hi : ∀ x, IsProbabilityMeasure (sampling (P x) m) := by
    have := h.prob
    intro x
    unfold sampling iid
    infer_instance
  have he (x : Θ) : MeasurableSet (event (P x) m t l A κ) := hm.preimage
    (measurable_prodMk_left (x := x))
  have hh := mintegral (h.msamples m) (measurable_one.indicator hm.compl)
  convert hh using 1
  funext x
  rw [← lintegral_indicator_one (he x).compl]
  exact lintegral_congr fun z => by simp [S,Set.indicator]

end GraphClustering.Few
end
