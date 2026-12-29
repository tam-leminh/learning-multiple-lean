module

public import CouplingErrors
public import Lemma22
public import CyclePureMoment

/-! One product sample for both centered scores and the scores on unshifted noise. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Coupling

variable {n M : ℕ} {I σ κ : Type} [Fintype I] [Fintype σ] [Fintype κ]
variable {A : I → Coordinate (Fin n) κ} {s : I → σ} {u C C₀ L η : ℝ}


abbrev Blocks (σ : Type) (n : ℕ) (κ : Type) := σ → Fin n × κ → ℝ

def blocks (σ : Type) [Fintype σ] (n : ℕ) (κ : Type) [Fintype κ] :=
  Measure.pi (fun _ : σ => noise (Fin n × κ))

instance blocks_prob (σ : Type) [Fintype σ] (n : ℕ) (κ : Type) [Fintype κ] :
    IsProbabilityMeasure (blocks σ n κ) := by
  unfold blocks noise
  infer_instance

def shifted (M : ℕ) (A : I → Coordinate (Fin n) κ) (s : I → σ)
    (z : Blocks σ n κ) (i : I) := (A i).centered M (z (s i))

def plain (M : ℕ) (A : I → Coordinate (Fin n) κ) (s : I → σ)
    (z : Blocks σ n κ) (i : I) :=
  weightedScore M (A i).c (A i).H (noiseMatrix (z (s i)))

theorem mcenter (M : ℕ) (a : Coordinate (Fin n) κ) :
    Measurable (a.centered M) := by
  have hm (k : ℕ) : Measurable fun z : Fin n × κ → ℝ => Cycle.cycle k a.H (noiseMatrix z + a.offset) := by
    unfold Cycle.cycle
    refine Measurable.div_const ?_ _
    change Measurable fun z : Fin n × κ → ℝ =>
      wick (tracePolynomial κ a.H k) (fun e => z e + a.offset e.1 e.2)
    unfold wick
    refine measurable_fun_sum _ fun d _ => measurable_const.mul ?_
    exact measurable_fun_prod _ fun e _ =>
      (Polynomial.continuous_aeval (A := ℝ) (Polynomial.hermite (d e))).measurable.comp
        ((measurable_pi_apply e).add (measurable_const (a := a.offset e.1 e.2)))
  have h : Measurable (a.value M) := by
    unfold Coordinate.value weightedScore
    exact measurable_fun_sum _ fun k _ => measurable_const.mul (hm k)
  exact h.sub measurable_const

omit [Fintype I] [Fintype σ] in
theorem mshifted (M : ℕ) (A : I → Coordinate (Fin n) κ) (s : I → σ) :
    Measurable (shifted M A s) :=
  Measurable.of_eval fun i => (mcenter M (A i)).comp (measurable_pi_apply (s i))

omit [Fintype I] in
theorem mplain (M : ℕ) (A : I → Coordinate (Fin n) κ) (s : I → σ) :
    Measurable (plain M A s) := by
  have h : Measurable (pureScore M A s) := measurable_unshiftedScore _ _ _ _
  have he : plain M A s = pureScore M A s ∘ (fun z : Blocks σ n κ => Function.uncurry z) := rfl
  rw [he]
  exact h.comp (noise_uncurry σ (Fin n × κ)).measurable

omit [Fintype I] in
theorem plain_law (M : ℕ) (A : I → Coordinate (Fin n) κ) (s : I → σ) :
    (blocks σ n κ).map (plain M A s) = (noise (σ × Fin n × κ)).map (pureScore M A s) := by
  have h : Measurable (pureScore M A s) := measurable_unshiftedScore _ _ _ _
  rw [← (noise_uncurry σ (Fin n × κ)).map_eq,
    Measure.map_map h (noise_uncurry σ (Fin n × κ)).measurable]
  rfl

end GraphClustering.Coupling
end
