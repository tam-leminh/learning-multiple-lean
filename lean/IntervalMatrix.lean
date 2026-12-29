module

public import IntervalFamily

/-! The matrix prior needs only the target density bound and the ball and strip bound. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {m n p d : ℕ} {V b η : ℝ} {θ : Θ → Three.Law}


def DensityBound (μ : Measure Θ) (c : Θ → ℝ) (K : ℝ) :=
  μ.map c ≤ ENNReal.ofReal K • (volume : Measure ℝ)

theorem density_bound {f : ℝ → ℝ≥0∞} {K : ℝ} (h : μ.map c = volume.withDensity f)
    (hf : ∀ᵐ z ∂volume, f z ≤ ENNReal.ofReal K) : DensityBound μ c K := by
  unfold DensityBound
  rw [h]
  refine Measure.le_iff.mpr fun S hS => ?_
  rw [withDensity_apply _ hS,smul_apply,smul_eq_mul,← setLIntegral_const]
  exact lintegral_mono_ae (ae_restrict_of_ae hf)

theorem DensityBound.strip {K : ℝ} (h : DensityBound μ c K)
    (hc : Measurable c) (hK : 0 ≤ K) (x : Θ) (he : 0 < ε) :
    μ.real (Interval.strip c x ε) ≤ 2*K*ε := by
  let I := Set.Icc (c x - ε) (c x + ε)
  have hh := (show μ.map c I ≤ (ENNReal.ofReal K • (volume : Measure ℝ)) I from h I)
  have hi : c ⁻¹' I = Interval.strip c x ε := by
    ext y
    simp only [Set.mem_preimage,I,Set.mem_Icc,Interval.strip,Set.mem_ofPred_eq,abs_le]
    constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
  rw [Measure.map_apply hc measurableSet_Icc,hi,smul_apply,smul_eq_mul,
    Real.volume_Icc,← ENNReal.ofReal_mul hK,show K*(c x+ε-(c x-ε)) = 2*K*ε by ring] at hh
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hh

def matrixTarget (θ : Θ → Three.Law) (x : Θ) := (θ x).target
def matrixGap (θ : Θ → Three.Law) (x y : Θ) := Three.gap (θ x) (θ y)

structure MatrixPrior (μ : Measure Θ) (θ : Θ → Three.Law) (d : ℕ) (V : ℝ) : Prop where
  positive : 0 < V
  target : Measurable (matrixTarget θ)
  density : DensityBound μ (matrixTarget θ) (V/2)
  volume : ∀ᵐ x ∂μ, ∀ r ε : ℝ, 0 < r → r ≤ 1 → 0 < ε → ε ≤ 1 →
    μ.real {y | Three.gap (θ x) (θ y) ≤ r ∧ |(θ y).target - (θ x).target| ≤ ε} ≤
      V * r ^ d * min 1 (ε/r)

theorem MatrixPrior.prior (h : MatrixPrior μ θ d V) :
    Prior μ (matrixTarget θ) (matrixGap θ) d V := by
  have := h.positive
  refine ⟨this,h.target,Eventually.of_forall (fun x ε he _ => ?_),h.volume⟩
  exact (h.density.strip h.target (by positivity) x he).trans_eq (by ring)

def matrix (θ : Θ → Three.Law) (rows : Three.Rows n) (p : ℕ) (η : ℝ) (x : Θ) :=
  groupExperiment rows (θ x) η p

/-- No choice of radius or arc is needed for this bound. It holds for
every prior satisfying the two mass assumptions of the three-group case. -/
theorem lemma15_three [IsProbabilityMeasure μ] (m : ℕ) [NeZero m]
    (h : MatrixPrior μ θ d V) (hb : 1 ≤ b) :
    ∃ t : Probe.Design (max 44 b) (probeTolerance (1/4)), Probe.TestGuarantee t ∧
    ∀ᶠ A in atTop, ∀ c₀, 0 < c₀ → c₀ ≤ 1 → ∀ η : ℝ, 0 < η → η < 1 →
      ∀ W : ℝ, 0 < W →
      let C := Three.constant b (Three.margin (η/m))
      ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b → ∀ rows : Three.Rows n,
        Valid μ nullContext (matrix θ rows p (η/m)) (matrixTarget θ) (matrixGap θ)
          m d t 1 V A η C W c₀ := by
  obtain ⟨t,ht,ha⟩ := proposition29_three m hb
  refine ⟨t,ht,?_⟩
  filter_upwards [ha,eventually_ge_atTop 1] with A hu hA
  intro c₀ hc hc' η he he' W hW C
  obtain ⟨hC,hh⟩ := hu c₀ hc hc' η he he' W hW
  filter_upwards [hh,(clock_inf (critical_one hc.le).1).eventually (eventually_ge_atTop 16)]
    with n hn ht'
  intro p hp rows
  obtain ⟨h1,h2⟩ := hn p hp rows
  refine valid h.prior (size (hb.trans (le_max_right 44 b)) (by norm_num) hA hC ht') ?_
  exact ⟨Eventually.of_forall (fun x => ⟨rfl,(h1 (θ x)).2⟩),
    Eventually.of_forall fun x => Eventually.of_forall fun y => h2 (θ x) (θ y)⟩

end GraphClustering.Interval
end
