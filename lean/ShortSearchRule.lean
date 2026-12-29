module

public import ShortSearchAverage
public import GraphRule

/-! The shorter search as an observed estimator, with the same seed for its profile and covariance. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open Degree LocalLaw Inference CandidateNet Replicate GraphInputs GraphSearch

variable {ℓ m n p : ℕ} [NeZero ℓ] [NeZero m] {F : Classes ℓ}
variable {P : Population ℓ} {B₁ B₂ C D K r b : ℝ} {g : Cube.Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

abbrev Report (f : GraphSample.Rule m) :=
  ∀ a n p, GraphSample.Data m n p × (f a n p).seed → Path.Space

def rule (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) : GraphSample.Rule m :=
  fun a n _ => {
    seed := Fin m → GraphSample.Seed n
    random := Kernel.const _ (iid m (GraphSample.coins n))
    output := estimate S B₂ g a ∘ GraphSample.complete F
    measurable := (measurable_estimate S B₂ g a).comp (GraphSample.measurable_complete F) }

def selected (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) : Report (rule (m := m) S B₂ g) :=
  fun a _ _ => profile S B₂ g a ∘ GraphSample.complete F

theorem measurable_selected (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) (n p : ℕ) :
    @Measurable _ _ _ (borel Path.Space) (selected (m := m) S B₂ g a n p) := by
  let _ := borel Path.Space
  exact (measurable_profile S B₂ g a).comp (GraphSample.measurable_complete F)

theorem output_le (S : Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (a : Info) (n p : ℕ) :
    ∀ w, |(rule (m := m) S B₂ g a n p).output w| ≤ 1 :=
  fun _ => clip_le _

def Rate (F : Classes ℓ) (g : Cube.Given) (f : GraphSample.Rule m) (u : Report f) (b : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b → ∀ P ∈ F.atLevel 1,
    let a := supplied g P
    let e := f a n p
    let μ := GraphSample.law P m n p ⊗ₘ e.random
    let δ := fun w => ‖u a n p w - GraphInputs.image P.η P.triple‖
    μ {w | C * (δ w + √(log n / n)) < |e.output w - P.covariance|} ≤ ENNReal.ofReal (C / n) ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 → μ {w | r < δ w} ≤
      ENNReal.ofReal (C * (1 + log (1/r)) / √(log n / 6))

theorem rule_bound (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hm : m = 2 * Cube.dimension ℓ g) (hb : 1 ≤ b) :
    Rate F g (rule (m := m) S B₂ g) (selected S B₂ g) b := by
  obtain ⟨C,hC,h⟩ := average S hB hB' hm hb
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop 0,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hr hn hN
  intro p hs P hP
  have := GraphSample.original_prob P p F.positive (F.box P.η hP.1) hN
  have := GraphSample.graph_prob P m n p
  have e := Measure.compProd_const (μ := GraphSample.law P m n p)
    (ν := iid m (GraphSample.coins n))
  have hμ : GraphSample.law P m n p ⊗ₘ (rule S B₂ g (supplied g P) n p).random =
      (GraphSample.law P m n p).prod (iid m (GraphSample.coins n)) := e
  have hq := hr p hs P hP
  dsimp only
  rw [hμ,← clock_fine hn (l := 1) (by linarith [scale_pos hn])]
  exact hq

end GraphClustering.ShortSearch
end
