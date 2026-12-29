module

public import FewThree
public import Lemma15

/-! The cube law as a measurable function of the original cube coordinates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem minside {E : Type} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (f : Point i j g → E) (hf : ∀ x ∈ Cube.cube z r, ContinuousAt f x) :
    Measurable fun x => f (inside z r x) := by
  have hm : MeasurableSet (Cube.cube z r) := by
    change MeasurableSet {x | x ∈ Cube.box z (fun _ => r)}
    simp only [mem_box,Set.ofPred_forall,← Real.norm_eq_abs]
    exact MeasurableSet.iInter fun k => measurableSet_le
      (((measurable_pi_apply k).sub_const _).norm) measurable_const
  have hc : ContinuousOn f (Cube.cube z r) := fun x hx => (hf x hx).continuousWithinAt
  convert hc.measurable_piecewise (continuousOn_const (c := f z)) hm using 1
  funext x
  by_cases hx : x ∈ Cube.cube z r <;> simp [Set.piecewise,inside,hx]

theorem mcoordinates (h : Region P a u U z r K) :
    Measurable fun x => coords P (inside z r x) :=
  minside _ fun x hx => (h.member x hx).smooth.continuousAt

theorem mtriple (h : Region P a u U z r K) (l : ℝ) :
    Measurable fun x => (h.pop l x).triple := by
  have he (x : Point i j g) : (h.pop l x).triple = triple P (inside z r x) :=
    law_triple P _ (h.member _ (h.inside_mem x)).toValid
  simp_rw [he]
  exact minside _ fun x hx => (smooth_triple P (h.member x hx).regular).continuousAt

theorem mtau (h : Region P a u U z r K) (l : ℝ) : Measurable fun x => (h.pop l x).τ :=
  (mcoordinates h).snd.fst

theorem mstrength (h : Region P a u U z r K) (l : ℝ) : Measurable fun x => (h.pop l x).ν :=
  (measurable_const (a := multiplier l)).mul (mcoordinates h).snd.snd

theorem mloading (h : Region P a u U z r K) (l : ℝ) (k : Fin ℓ) :
    Measurable fun x => (h.pop l x).b k := by
  have hc (j' : Fin 3) : Measurable fun x => (coords P (inside z r x)).1 k j' :=
    (measurable_pi_apply j').comp ((measurable_pi_apply k).comp (mcoordinates h).fst)
  change Measurable fun x => ∑ j' : Fin 3, ENNReal.ofReal ((coords P (inside z r x)).1 k j') •
    Measure.dirac (j'.val : ℝ)
  apply Measure.measurable_of_measurable_coe
  intro S _
  simp only [sum_apply,smul_apply,smul_eq_mul]
  exact measurable_fun_sum _ fun j' _ => (hc j').ennreal_ofReal.mul measurable_const

theorem mloads (h : Region P a u U z r K) (l : ℝ) (v : Fin n → Label ℓ) :
    Measurable fun x => loadingLaw (h.pop l x).b v := by
  let _ (i' : Fin n) (x : Point i j g) : IsProbabilityMeasure ((h.pop l x).b (v i').1) :=
    (h.pop l x).prob _
  exact mseries (μ := fun i' x => (h.pop l x).b (v i').1) fun i' => mloading h l _

end GraphClustering.Few
end
