module

public import ReplicateInitial
public import ReplicateAngles

/-! The three-group inputs to the joint angular bound, with a singleton context. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {K b ε : ℝ} {r : Three.Rows n} {θ ϕ : Three.Law}

abbrev nullContext := Measure.dirac ()

def groups (r : Three.Rows n) (θ : Three.Law) (K : ℝ) (p : ℕ) :
    Model Unit (E p × E n) n p where
  μ := fun _ => Three.base p n
  prob := by intro; unfold Three.base; infer_instance
  a := fun _ x => if Three.Keep r θ K x.1 x.2 then 1 else 0
  ma := fun _ => Measurable.ite (Three.mkeep r θ measurable_fst measurable_snd K)
    measurable_const measurable_const
  M := fun x => Three.M r θ x.1 x.2
  mM := Three.mM r θ measurable_fst measurable_snd
  w := Prod.fst
  mw := measurable_fst

def groupSource (p n : ℕ) := (Three.base p n).map (fun x => ((),x))

def groupEvent (r : Three.Rows n) (θ : Three.Law) (K : ℝ) (p : ℕ) :
    Set (Unit × E p × E n) := {x | Three.Keep r θ K x.2.1 x.2.2}

theorem initial28 (h : Three.Guarantee r θ b ε p) :
    Initial nullContext (groups r θ (Three.margin ε) p) (groupSource p n)
      (groupEvent r θ (Three.margin ε) p) ε := by
  have hm : Measurable (fun x : E p × E n => ((),x)) := measurable_const.prodMk measurable_id
  have he : MeasurableSet (groupEvent r θ (Three.margin ε) p) :=
    Three.mkeep r θ measurable_snd.fst measurable_snd.snd _
  refine ⟨?_,he,?_,?_,?_⟩
  · unfold groupSource Three.base
    exact ⟨by rw [Measure.map_apply hm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  · rw [groupSource,Measure.map_apply hm he]
    exact h.probability
  · intro o x hx
    by_contra ht
    exact hx (ite_eq_right ht)
  · intro F hF
    rw [← lintegral_indicator he,groupSource,lintegral_map (hF.indicator he) hm,
      nullContext,lintegral_dirac]
    refine lintegral_congr fun x => ?_
    by_cases hx : Three.Keep r θ (Three.margin ε) x.1 x.2 <;>
      simp [groups,groupEvent,Set.indicator,hx]

abbrev groupMark (n : ℕ) := fun _ : Unit => stdGaussian (E n)

theorem group_packed (r : Three.Rows n) (θ ϕ : Three.Law) (K : ℝ) (w v : E p) :
    (∫⁻ o, packed (groupMark n) (groupMark n)
      (pairWeight (groups r θ K p) (groups r ϕ K p)) o (w,v) ∂nullContext) =
      Three.productWeight r θ ϕ K 1 w v := by
  rw [nullContext,lintegral_dirac,packed]
  have hm := mpairWeight (groups r θ K p) (groups r ϕ K p) ()
  have ht : Measurable (fun z : E n × E n =>
      pairWeight (groups r θ K p) (groups r ϕ K p) () ((w,z.1),(v,z.2))) :=
    hm.comp ((measurable_const.prodMk measurable_fst).prodMk (measurable_const.prodMk measurable_snd))
  rw [lintegral_prod _ ht.aemeasurable]
  apply lintegral_congr
  intro z
  apply lintegral_congr
  intro x
  rw [Three.product_kernel r θ ϕ K measurable_one]
  by_cases ha : Three.Keep r θ K w z <;> by_cases hb : Three.Keep r ϕ K v x <;>
    simp [pairWeight,groups,ha,hb,Three.conditional]

def single28 (h : Three.PairBounds r θ ϕ K b p) :
    Single nullContext (groups r θ K p) (groups r ϕ K p) 1 (Three.gap θ ϕ)
      (Three.constant b K) (1/4) where
  d := Three.angleDensity r θ ϕ K 1
  md := h.measurable _ measurable_one
  support := h.supported _
  bound := h.original
  image := by
    rw [← h.law _ measurable_one]
    exact angle_image (μ := groupMark n) (ν := groupMark n)
      (mpairWeight (groups r θ K p) (groups r ϕ K p)) (group_packed r θ ϕ K)


end GraphClustering.Replicate
end
