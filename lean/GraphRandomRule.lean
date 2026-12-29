module

public import GraphRandomColors
public import GraphSweep
public import GraphRule

/-! A single observation rule driven by posterior bits and independent color bits. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphApprox GraphClustering.Path.Color GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphRandom

variable {ℓ n m p k j : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {B₁ B₂ δ A D b α R K C l t : ℝ} {g : Cube.Given} {levels : ℕ → ℝ}
variable {S : CandidateNet.Setup F B₁}
variable [NeZero m]


abbrev SeedBits (m n : ℕ) (B₂ : ℝ) (k : ℕ) := BitPosterior.Bits m n × Codes m n B₂ k

def output (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (k : ℕ)
    (a : CandidateNet.Info) (w : Data m n p × SeedBits m n B₂ k) : ℝ :=
  GraphSweep.estimate S B₂ g a (colors w.2.2) (BitPosterior.complete F (w.1,w.2.1))

theorem output_meas (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (k : ℕ)
    (a : CandidateNet.Info) :
    Measurable (output (m := m) (n := n) (p := p) S B₂ g k a) := by
  apply measurable_from_prod_countable_left
  intro y
  have hh : Measurable (fun x : Data m n p => (x,y.1)) :=
    measurable_id.prodMk measurable_const
  exact (GraphSweep.measurable_estimate (p := p) S B₂ g a (colors y.2)).comp
    ((BitPosterior.measurable_complete F).comp hh)

def rule (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (k : ℕ) : Rule m :=
  fun a n _ => {
    seed := SeedBits m n B₂ k
    random := Kernel.const _ ((BitPosterior.law m n).prod (codes m n B₂ k))
    output := output S B₂ g k a
    measurable := output_meas S B₂ g k a }

def miss (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ)
    (t : ℝ) (z : Codes m n B₂ k) : Set (GraphSearch.Obs m n p ℓ) :=
  {y | t < |GraphSweep.estimate S B₂ g (CandidateNet.supplied g P) (colors z) y - P.covariance|}

theorem measurable_miss (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given)
    (P : Population ℓ) (t : ℝ) (z : Codes m n B₂ k) :
    MeasurableSet (miss (p := p) S B₂ g P t z) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((GraphSweep.measurable_estimate S B₂ g _ _).sub measurable_const))

theorem failure_eq (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given)
    (k : ℕ) (P : Population ℓ) (n p : ℕ) (t : ℝ)
    [IsProbabilityMeasure (law P m n p)] :
    failure (law P m n p) (rule S B₂ g k (CandidateNet.supplied g P) n p) P.covariance t =
      ∫⁻ z, ((law P m n p).prod (BitPosterior.law m n))
        (BitPosterior.complete F ⁻¹' miss S B₂ g P t z) ∂codes m n B₂ k := by
  let a := CandidateNet.supplied g P
  let U := {w : Data m n p × SeedBits m n B₂ k | t < |output S B₂ g k a w - P.covariance|}
  have hu : MeasurableSet U := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp ((output_meas S B₂ g k a).sub measurable_const))
  have hp := measurePreserving_prodAssoc (law P m n p) (BitPosterior.law m n) (codes m n B₂ k)
  change (law P m n p ⊗ₘ Kernel.const _ ((BitPosterior.law m n).prod (codes m n B₂ k))) U = _
  rw [Measure.compProd_const, ← hp.measure_preimage hu.nullMeasurableSet,
    Measure.prod_apply_symm (hp.measurable hu)]
  rfl

omit [NeZero m] in
theorem integral_good {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ≥0∞) {E : Set Ω} (hE : MeasurableSet E)
    {cost ε : ℝ≥0∞} (he : μ Eᶜ ≤ cost) (h : ∀ x ∈ E, f x ≤ ε) (hu : ∀ x, f x ≤ 1) :
    (∫⁻ x, f x ∂μ) ≤ cost + ε := by
  calc
    _ ≤ ∫⁻ x, Eᶜ.indicator 1 x + ε ∂μ := by
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ E
      · exact (h x hx).trans le_add_self
      · rw [Set.indicator_of_mem hx, Pi.one_apply]
        exact (hu _).trans le_self_add
    _ = μ Eᶜ + ε := by
      rw [lintegral_add_left (measurable_one.indicator hE.compl),
        lintegral_indicator_one hE.compl, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_left he _

theorem averaged (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given)
    (k : ℕ) (P : Population ℓ) (p : ℕ) (t : ℝ) (hP : P ∈ F.atLevel l)
    (hn : 4 * F.R^2 / F.δ ≤ n)
    [IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F))] :
    failure (law P m n p) (rule S B₂ g k (CandidateNet.supplied g P) n p) P.covariance t ≤
      (∫⁻ x, ∫⁻ z, Cycle.ScaleData.law m n p (display P x ⁻¹' miss S B₂ g P t z)
        ∂codes m n B₂ k ∂iid m (fitted F P n p)) + BitPosterior.cost m n ℓ := by
  have := original_prob P p F.positive (F.box P.η hP.1) hn
  have := graph_prob P m n p
  have : IsProbabilityMeasure (fitted F P n p) := by unfold fitted; infer_instance
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  let f := fun (z : Codes m n B₂ k) (x : Sources m n p ℓ) =>
    Cycle.ScaleData.law m n p (display P x ⁻¹' miss S B₂ g P t z)
  have hm : Measurable (Function.uncurry f) := by
    refine measurable_from_prod_countable_right fun z => ?_
    exact measurable_measure_prodMk_left
      ((measurable_miss S B₂ g P t z).preimage (measurable_display (m := m) (p := p) P))
  have hm' : Measurable (fun z => ∫⁻ x, f z x ∂iid m (fitted F P n p)) :=
    measurable_of_countable _
  rw [failure_eq]
  calc
    _ ≤ ∫⁻ z, (∫⁻ x, f z x ∂iid m (fitted F P n p)) + BitPosterior.cost m n ℓ
        ∂codes m n B₂ k := by
      refine lintegral_mono fun z => ?_
      have he := measurable_miss (p := p) S B₂ g P t z
      refine (BitPosterior.transfer F (law P m n p) he).trans_eq ?_
      rw [average F F.positive (F.box P.η hP.1) hn he]
    _ = _ := by
      rw [lintegral_add_left hm',lintegral_lintegral_swap hm.aemeasurable,
        lintegral_const,measure_univ,mul_one]

end GraphClustering.GraphRandom
end
