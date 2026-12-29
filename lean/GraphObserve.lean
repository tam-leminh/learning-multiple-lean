module

public import GraphSampling
public import MatrixSearchGeneralData
public import GraphSearchBase

/-! Projection to the observed graphs and features. Auxiliary draws from the analysis law are erased. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}


abbrev Data (m n p : ℕ) := View (Graph n) m n p

def graph (t : Likelihood.Visible n ℓ) : Graph n :=
  match t with | some (x,_) => x | none => fun _ => false

def forget (t : View (Likelihood.Visible n ℓ) m n p) : Data m n p :=
  (fun i => graph (t.1 i),t.2)

def law (P : Population ℓ) (m n p : ℕ) := (graphView P m n p).map forget

omit [NeZero ℓ] in
theorem measurable_forget : Measurable (forget (ℓ := ℓ) (m := m) (n := n) (p := p)) :=
  by
    have h : Measurable fun t : View (Likelihood.Visible n ℓ) m n p => fun i => graph (t.1 i) :=
      Measurable.of_eval fun i => (measurable_of_countable (graph (n := n) (ℓ := ℓ))).comp
        ((measurable_pi_apply i).comp measurable_fst)
    exact h.prodMk measurable_snd

def observe (P : Population ℓ) (v : Sources m n p ℓ) (z : Cycle.ScaleData.Sample m n p) :
    Data m n p :=
  (fun i => (v i).2.1.2.1,bundle z +
    fun i => Likelihood.signal P (v i).1 (v i).2.1.1 (v i).2.2)

def complete (F : Classes ℓ) (w : Data m n p × (Fin m → Seed n)) : GraphSearch.Obs m n p ℓ :=
  (fun i => (w.1.1 i, draw F (w.1.1 i) (w.2 i)),w.1.2)


theorem measurable_aux (F : Classes ℓ) {Ω : Type} [MeasurableSpace Ω]
    {u : Ω → Fin m → Graph n} {r : Ω → Fin m → Seed n} (hu : Measurable u) (hr : Measurable r) :
    Measurable (fun w : Ω => fun i => (u w i,draw F (u w i) (r w i))) := by
  refine Measurable.of_eval (X := fun _ : Fin m => Graph n × (Fin n → Fin ℓ))
    (f := fun w : Ω => fun i => (u w i,draw F (u w i) (r w i))) fun i => ?_
  have hx : Measurable (fun w : Ω => u w i) := (measurable_pi_apply i).comp hu
  have hy : Measurable (fun w : Ω => r w i) := (measurable_pi_apply i).comp hr
  have hh := (draw_joint (n := n) F).comp (hx.prodMk hy)
  simp only [Function.comp_def] at hh
  exact hx.prodMk hh

theorem measurable_complete (F : Classes ℓ) :
    Measurable (complete (m := m) (n := n) (p := p) F) := by
  have hx : Measurable fun w : Data m n p × (Fin m → Seed n) => w.1.1 := measurable_fst.fst
  have hy : Measurable fun w : Data m n p × (Fin m → Seed n) => w.1.2 := measurable_fst.snd
  have hr : Measurable fun w : Data m n p × (Fin m → Seed n) => w.2 := measurable_snd
  exact (measurable_aux F hx hr).prodMk hy

omit [NeZero ℓ] in
theorem shift_eq (P : Population ℓ) (w : Probe.E p) (v : Vertex n ℓ) (ij : Fin n × Fin p) :
    (Likelihood.signal P w v.1.1 v.2) ij =
      Cycle.shift (Cycle.cycleScale (Fin n) (Fin p)) P.ν (GraphInputs.X v)
        (GraphInputs.direction w.ofLp) ij.1 ij.2 := by
  simp only [Likelihood.signal,Angular.feature,Likelihood.signed,PairCount.bit,
    GraphInputs.X,Path.vertexSignal,Path.signal,Probe.outer,GraphInputs.direction,
    PiLp.smul_apply,smul_eq_mul,Cycle.shift,Cycle.cycleScale,
    Matrix.smul_apply,Matrix.vecMulVec_apply,Fintype.card_fin,
    sqrt_div' _ (Nat.cast_nonneg n)]
  simp only [div_eq_mul_inv]
  ring

omit [NeZero ℓ] in
theorem observe_preserving (P : Population ℓ) (m n p : ℕ)
    [IsProbabilityMeasure (Likelihood.drawLaw P n p)] :
    MeasurePreserving (Function.uncurry (observe P))
      ((iid m (Likelihood.drawLaw P n p)).prod (Cycle.ScaleData.law m n p)) (law P m n p) := by
  have he : MeasurePreserving Replicate.encode (Likelihood.drawLaw P n p) (graphSource P n p) :=
    ⟨mencode,rfl⟩
  have hp : IsProbabilityMeasure (graphSource P n p) :=
    (Measure.isProbabilityMeasure_map_iff mencode.aemeasurable).mpr inferInstance
  have h := (iid_map he m).prod (bundle_law m n p)
  let M := fun x : Hidden n p ℓ => Likelihood.signal P x.1 x.2.1 x.2.2
  have hr : MeasurePreserving (MatrixSearch.General.read M)
      ((iid m (graphSource P n p)).prod (standard m n p)) (graphView P m n p) :=
    ⟨MatrixSearch.General.measurable_read (mgraphSignal P),rfl⟩
  have hf : MeasurePreserving forget (graphView P m n p) (law P m n p) := ⟨measurable_forget,rfl⟩
  exact hf.comp (hr.comp h)

end GraphClustering.GraphSample
end
