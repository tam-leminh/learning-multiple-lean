module

public import Restricted
public import Proposition29

/-! Products at the same observation for a full interval partition. Further reductions are allowed on the joint law. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {L F : Θ → Ω → ℝ≥0∞} {D : ι → Ω → ℝ≥0∞}


def bin (B : IntervalPartition ι ε) (c : Θ → ℝ) (i : ι) := c ⁻¹' B.interval i

theorem measurable_bin (hc : Measurable c) (B : IntervalPartition ι ε) (i : ι) :
    MeasurableSet (bin B c i) := by
  apply hc
  rcases B.shape i with h|h <;> rw [h] <;> simp

omit [MeasurableSpace Θ] in
theorem bin_close {i : ι} {x y : Θ} (hx : x ∈ bin B c i) (hy : y ∈ bin B c i) :
    |c y - c x| ≤ ε := by
  change c x ∈ B.interval i at hx
  change c y ∈ B.interval i at hy
  rcases B.shape i with h|h <;> rw [h] at hx hy <;>
    rcases hx with ⟨hx,hx'⟩ <;> rcases hy with ⟨hy,hy'⟩ <;> rw [abs_le] <;>
    constructor <;> linarith

def total (Q : Measure Ω) (D : ι → Ω → ℝ≥0∞) := ∑' i, ∫⁻ o, (D i o)^2 ∂Q

def product (Q : Measure Ω) (L : Θ → Ω → ℝ≥0∞) (x y : Θ) :=
  ∫⁻ o, L x o * L y o ∂Q

/-- The observation marginal in each bin can be any further reduction of
the restricted experiments, including a cut depending on all latent draws. -/
structure Dominated (μ : Measure Θ) (Q : Measure Ω) (c : Θ → ℝ)
    (B : IntervalPartition ι ε) (L : Θ → Ω → ℝ≥0∞) (D : ι → Ω → ℝ≥0∞) : Prop where
  meas : ∀ i, Measurable (D i)
  test : ∀ i, ∀ f : Ω → ℝ≥0∞, Measurable f →
    (∫⁻ o, D i o * f o ∂Q) ≤ ∫⁻ x in bin B c i, ∫⁻ o, L x o * f o ∂Q ∂μ

theorem Dominated.square (h : Dominated μ Q c B L D)
    (hm : ∀ᵐ x ∂μ, Measurable (L x)) (i : ι) :
    (∫⁻ o, (D i o)^2 ∂Q) ≤ ∫⁻ x in bin B c i, ∫⁻ y in bin B c i, product Q L x y ∂μ ∂μ := by
  simp only [sq]
  refine (h.test i _ (h.meas i)).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_of_ae hm] with x hx
  simpa only [mul_comm,product] using h.test i _ hx

theorem sum_bound [IsProbabilityMeasure μ] (hc : Measurable c) {M : ℝ≥0∞}
    (h : ∀ i, (∫⁻ o, (D i o)^2 ∂Q) ≤ M * μ (bin B c i)) :
    total Q D ≤ M := by
  rw [total,tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have hd : (↑s : Set ι).PairwiseDisjoint (bin B c) := by
    intro i _ j _ hij
    exact (B.disjoint hij).preimage c
  refine (sum_le_sum (fun i _ => h i)).trans ?_
  rw [← mul_sum,← measure_biUnion_finset hd (fun i _ => measurable_bin hc B i)]
  exact mul_le_of_le_one_right' (prob_le_one)

theorem dominated_likelihood [IsProbabilityMeasure μ] [SFinite Q]
    {K : Θ × Ω → ℝ≥0∞} (hK : Measurable K)
    (hred : ∀ᵐ x ∂μ, ∀ᵐ o ∂Q, K (x,o) ≤ L x o)
    (c : Θ → ℝ) (B : IntervalPartition ι ε) :
    Dominated μ Q c B L (B.likelihood μ c K) := by
  constructor
  · intro i
    exact hK.lintegral_prod_left' (μ := μ.restrict (bin B c i))
  intro i f hf
  have hh : Measurable (Function.uncurry fun x o => K (x,o)*f o) :=
    hK.mul (hf.comp measurable_snd)
  unfold IntervalPartition.likelihood
  have hm (o : Ω) : Measurable (fun x => K (x,o)) :=
    hK.comp (measurable_id.prodMk measurable_const)
  simp_rw [← lintegral_mul_const _ (hm _)]
  rw [← lintegral_lintegral_swap hh.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_of_ae hred] with x hx
  exact lintegral_mono_ae (hx.mono fun o ho => mul_le_mul_left ho _)

end GraphClustering.Interval
end
