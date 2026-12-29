module

public import LoadFisher
public import LoadTensor

/-!
Lemma 13. On a common-information segment at a fixed subcritical level,
the total variation distance of the observed network samples admits a
uniform square-root replication bound.

A finite signed change of basis for the three loading atoms makes all
entries of the Gaussian likelihood Gram matrix nonnegative. A small
inflation of the atom masses then controls the first three derivatives
of the retained likelihood. On the complementary event, revealing the
loadings costs O(n) in squared Hellinger distance per squared step, and
the event has probability O(1/n).
-/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.LocalLaw GraphClustering.Inference
open GraphClustering.LoadingPath
open scoped Topology ENNReal Classical
namespace GraphClustering.GraphSample

variable {ℓ : ℕ} [NeZero ℓ]

/-- The segment is shared by every choice of supplied quantities and
every bounded aspect ratio. The replication count has no upper bound. -/
theorem lemma13 (F : Classes ℓ) {l : ℝ} (hl : 0 < l) (hl' : l < 1) :
    ∃ (r c : ℝ) (Q : ℝ → Population ℓ), 0 < r ∧
      (∀ s ∈ Set.Icc (-r) r, Q s ∈ F.atLevel l ∧ (Q s).covariance = c-s) ∧
      (∀ g s t, s ∈ Set.Icc (-r) r → t ∈ Set.Icc (-r) r →
        CandidateNet.supplied g (Q s) = CandidateNet.supplied g (Q t)) ∧
      ∀ b : ℝ, 1 ≤ b → ∃ C : ℝ, 0 < C ∧
        ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b → ∀ m : ℕ, 0 < m →
          ∀ s t, s ∈ Set.Icc (-r) r → t ∈ Set.Icc (-r) r →
            Cycle.eventTV (law (Q s) m n p) (law (Q t) m n p) ≤
              C * √(m:ℝ) * |s-t| := by
  obtain ⟨P,hP,hcurve⟩ := curve F hl hl'
  obtain ⟨u,δ,C,hI⟩ := hP.inflation
  obtain ⟨r,c,a,Q,ha,hQ⟩ := hcurve u hI.low
  obtain ⟨L,D,hD⟩ := ha.regular
  have h (s : ℝ) (hs : s ∈ Set.Icc (-r) r) := hQ s (Fisher.inside ha.radius hs)
  refine ⟨r,c,Q,ha.radius,fun s hs => ⟨(h s hs).2.1,(h s hs).2.2.1⟩,
    fun g s t hs ht => ((h s hs).2.2.2 g).trans ((h t ht).2.2.2 g).symm,?_⟩
  intro b hb
  obtain ⟨K,hK⟩ := sparse_eventually P
  let H := hellingerConst P r K C L D b δ
  have hpH : 0 < H := hD.constant_pos hI hb K
  refine ⟨2*√H,by positivity,?_⟩
  filter_upwards [hK,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*F.R^2/F.δ))] with n hn hsize
  intro p hside m _ s t hs ht
  have hv (y : ℝ) (hy : y ∈ Set.Icc (-r) r) : IsProbabilityMeasure (Empirical.law (Q y) n) :=
    PairTest.vertexLaw_prob F.positive (F.box _ (h y hy).2.1.1) (Q y).interaction.le hsize
  have hs' := hv s hs
  have ht' := hv t ht
  have : IsProbabilityMeasure (Likelihood.drawLaw (Q s) n p) :=
    by unfold Likelihood.drawLaw; infer_instance
  have : IsProbabilityMeasure (Likelihood.drawLaw (Q t) n p) :=
    by unfold Likelihood.drawLaw; infer_instance
  have hu := hD.nonneg hs
  have hw := hD.nonneg ht
  have hsLaw := oneLaw_density hn (h s hs).1 hu p
  have htLaw := oneLaw_density hn (h t ht).1 hw p
  apply (tv_tensor (obsDensity_meas _ _) (obsDensity_meas _ _)
    (obsDensity_nonneg hn hu) (obsDensity_nonneg hn hw) hsLaw htLaw m).trans
  have hd := hD.hellinger hI hn hb hside hs ht
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hd) (by positivity :
    0 ≤ 2 * √(m:ℝ))).trans_eq ?_
  rw [sqrt_mul hpH.le,sqrt_sq_eq_abs]
  ring

end GraphClustering.GraphSample
end
