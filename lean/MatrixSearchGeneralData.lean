module

public import InferenceLaws

/-! Restriction to the first replicates of the actual observation distribution, and the
error event represented by a deterministic estimator in the randomized experiment. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.Replicate GraphClustering.Angular GraphClustering.Inference ProbabilityTheory
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch.General

variable {k m n p : ℕ} {X G Ω Θ : Type}
variable [MeasurableSpace X] [MeasurableSpace G] [MeasurableSpace Ω]
def first (h : k ≤ m) (x : Fin m → X) : Fin k → X := fun i => x (Fin.castLE h i)

theorem measurable_first (h : k ≤ m) :
    Measurable (first (X := X) h) :=
  Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE h i)

theorem iid_drop (μ : Measure X) [IsProbabilityMeasure μ] (m : ℕ) :
    MeasurePreserving (first (Nat.le_succ m)) (iid (m+1) μ) (iid m μ) := by
  have h := measurePreserving_piFinSuccAbove (fun _ => μ) (Fin.last m)
  have hp := measurePreserving_snd.comp h
  refine hp.congr (measurable_first _) (Eventually.of_forall fun x => ?_)
  funext i
  rw [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply]
  change x ((Fin.last m).succAbove i) = _
  rw [Fin.succAbove_last]
  rfl

theorem iid_first (μ : Measure X) [IsProbabilityMeasure μ] (h : k ≤ m) :
    MeasurePreserving (first h) (iid m μ) (iid k μ) := by
  induction m, h using Nat.le_induction with
  | base => exact MeasurePreserving.id _
  | succ m h ih => exact ih.comp (iid_drop μ m)

def firstView (h : k ≤ m) : View G m n p → View G k n p := Prod.map (first h) (first h)

theorem measurable_firstView (h : k ≤ m) :
    Measurable (firstView (G := G) (n := n) (p := p) h) :=
  (measurable_first h).prodMap (measurable_first h)

def read (M : X → Data n p) (w : (Fin m → G × X) × ArrayData m n p) :
    View G m n p := (ctx w.1, w.2 + fun i => M (lat w.1 i))

theorem measurable_read {M : X → Data n p} (hM : Measurable M) :
    Measurable (read (G := G) (m := m) M) := by
  have h : Measurable (ctx (m := m) (G := G) (X := X)) :=
    Measurable.of_eval fun i => (measurable_pi_apply i).fst
  exact (h.comp measurable_fst).prodMk (measurable_snd.add (Measurable.of_eval
    fun i => hM.comp (((measurable_pi_apply i).comp measurable_fst).snd)))

theorem observe_first (ρ : Measure (G × X)) [IsProbabilityMeasure ρ] (h : k ≤ m)
    {M : X → Data n p} (hM : Measurable M) :
    MeasurePreserving (firstView h) (observeLaw ρ M m) (observeLaw ρ M k) := by
  have hf := (iid_first ρ h).prod (iid_first (stdGaussian (Data n p)) h)
  refine ⟨measurable_firstView _, ?_⟩
  change (((iid m ρ).prod (standard m n p)).map (read M)).map (firstView h) =
    ((iid k ρ).prod (standard k n p)).map (read M)
  rw [Measure.map_map (measurable_firstView h) (measurable_read hM)]
  exact (Measure.map_map (measurable_read hM) hf.measurable).symm.trans
    (congrArg (fun u => u.map (read M)) hf.map_eq)

theorem deterministic_chance (ν : Θ → Measure Ω) (t : Θ → ℝ) (a : ℝ)
    {f : Ω → ℝ} (hf : Measurable f) (θ : Θ) [IsProbabilityMeasure (ν θ)] :
    chance ν t a (deterministic f hf) θ = ν θ {y | |f y - t θ| ≤ a} := by
  change (ν θ ⊗ₘ Kernel.const Ω (Measure.dirac ())) {z | |f z.1 - t θ| ≤ a} = _
  have hm : MeasurableSet {z : Ω × Unit | |f z.1 - t θ| ≤ a} :=
    measurableSet_le (continuous_abs.measurable.comp
      ((hf.comp measurable_fst).sub measurable_const)) measurable_const
  rw [Measure.compProd_const, Measure.prod_dirac,
    Measure.map_apply (show Measurable (fun x : Ω => (x, ())) from
      measurable_id.prodMk measurable_const) hm]
  rfl

theorem deterministic_error (ν : Θ → Measure Ω) (t : Θ → ℝ) (a : ℝ)
    {f : Ω → ℝ} (hf : Measurable f) (θ : Θ) [IsProbabilityMeasure (ν θ)] :
    1 - chance ν t a (deterministic f hf) θ = ν θ {y | a < |f y - t θ|} := by
  have hm : MeasurableSet {y | |f y - t θ| ≤ a} :=
    measurableSet_le (continuous_abs.measurable.comp (hf.sub measurable_const)) measurable_const
  have he : {y | a < |f y - t θ|} = {y | |f y - t θ| ≤ a}ᶜ := by
    ext y
    simp
  rw [deterministic_chance, he, measure_compl hm (measure_ne_top _ _), measure_univ]

end GraphClustering.MatrixSearch.General
end
