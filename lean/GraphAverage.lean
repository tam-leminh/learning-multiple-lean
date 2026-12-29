module

public import GraphObserve

/-! Averaging the Gaussian conditional error bound over fitted posterior draws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}


def display (P : Population ℓ) (x : Sources m n p ℓ) (z : Cycle.ScaleData.Sample m n p) :=
  GraphSearch.observe P.ν (fun i => (x i).2) (fun i => (x i).1.ofLp) z

omit [NeZero ℓ] in
theorem measurable_display (P : Population ℓ) :
    Measurable (Function.uncurry (display (m := m) (n := n) (p := p) P)) := by
  have h : Measurable (fun x : Sources m n p ℓ =>
      ((fun i => (x i).2),fun i => (x i).1.ofLp)) := by
    refine Measurable.prodMk (Measurable.of_eval fun i => (measurable_pi_apply i).snd) ?_
    exact Measurable.of_eval fun i => (WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i).fst
  exact (GraphSearch.measurable_observe P.ν).comp
    ((h.comp measurable_fst).prodMk measurable_snd)

theorem complete_eq (F : Classes ℓ) (P : Population ℓ) (x : Sources m n p ℓ)
    (r : Fin m → Seed n) (z : Cycle.ScaleData.Sample m n p) :
    complete F (observe P x z,r) = display P (replaceAll F (x,r)) z := by
  refine Prod.ext rfl ?_
  funext i
  ext ij
  change z i ij + (Likelihood.signal P (x i).1 (x i).2.1.1 (x i).2.2) ij = _
  rw [shift_eq]
  rfl

theorem average (F : Classes ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))]
    {B : Set (GraphSearch.Obs m n p ℓ)} (hB : MeasurableSet B) :
    (law P m n p).prod (iid m (coins n)) (complete F ⁻¹' B) =
      ∫⁻ x, Cycle.ScaleData.law m n p (display P x ⁻¹' B) ∂iid m (fitted F P n p) := by
  have := original_prob P p hδ hη hn
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  have h₁ := ((observe_preserving P m n p).prod (MeasurePreserving.id (iid m (coins n)))).comp
    (shuffle_preserving (iid m (Likelihood.drawLaw P n p)) (iid m (coins n))
      (Cycle.ScaleData.law m n p))
  have h₂ := (replaceAll_preserving F p m hδ hη hn).prod
    (MeasurePreserving.id (Cycle.ScaleData.law m n p))
  have hB' := hB.preimage (measurable_display P)
  have he : (iid m (fitted F P n p)).prod (Cycle.ScaleData.law m n p)
      (Function.uncurry (display P) ⁻¹' B) =
      ∫⁻ x, Cycle.ScaleData.law m n p (display P x ⁻¹' B) ∂iid m (fitted F P n p) := by
    rw [Measure.prod_apply hB']
    rfl
  rw [← he, ← h₁.measure_preimage (hB.preimage (measurable_complete F)).nullMeasurableSet,
    ← h₂.measure_preimage hB'.nullMeasurableSet]
  congr 1
  ext w
  change complete F (observe P w.1.1 w.2,w.1.2) ∈ B ↔ display P (replaceAll F w.1) w.2 ∈ B
  rw [complete_eq]

theorem transfer (F : Classes ℓ) (hδ : 0 < δ) (hη : InBox δ R P.η)
    (hn : 4*R^2/δ ≤ n) [IsProbabilityMeasure (Path.Basis.walkLaw P (CandidateNet.fit F) (n := n))]
    {B : Set (GraphSearch.Obs m n p ℓ)} (hB : MeasurableSet B)
    {E : Set (Sources m n p ℓ)} (hE : MeasurableSet E) {cost ε : ℝ≥0∞}
    (he : iid m (fitted F P n p) Eᶜ ≤ cost)
    (h : ∀ x ∈ E, Cycle.ScaleData.law m n p (display P x ⁻¹' B) ≤ ε) :
    (law P m n p).prod (iid m (coins n)) (complete F ⁻¹' B) ≤ cost + ε := by
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  have hf : IsProbabilityMeasure (fitted F P n p) := by unfold fitted; infer_instance
  rw [average F hδ hη hn hB]
  calc
    _ ≤ ∫⁻ x, Eᶜ.indicator 1 x + ε ∂iid m (fitted F P n p) := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ E
      · exact (h x hx).trans le_add_self
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact prob_le_one.trans le_self_add
    _ = iid m (fitted F P n p) Eᶜ + ε := by
      rw [lintegral_add_left (measurable_one.indicator hE.compl),
        lintegral_indicator_one hE.compl, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_left he _

end GraphClustering.GraphSample
end
