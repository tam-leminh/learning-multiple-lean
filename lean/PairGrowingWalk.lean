module

public import PairGrowingHyp
public import Lemma18

/-! Use the same degree candidate under both generating populations in Proposition 3. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.PairTest

variable {ℓ n p : ℕ} {P : Population ℓ}

/-- The true-law event of Lemma 18, with a fixed failure exponent. -/
def WalkEstimate (P : Population ℓ) (B₁ B₂ d D c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, let θ := fun _ : Graph n => P.η
    IsProbabilityMeasure (walkLaw P θ) ∧
    MeasurableSet (walkSuccess P θ B₁ B₂ 4 d D c) ∧
    1 - 95 * Path.scale n ≤ (walkLaw P θ).real (walkSuccess P θ B₁ B₂ 4 d D c)

def growingK (D c d : ℝ) := max 0 (signalFactor D (min d (4/2)) * c)

def overlap (P : Population ℓ) (e : Triple ℓ) :=
  ⟪Path.profile (profileVector P),Path.profile (vector P.η (fromTriple P.η e))⟫

private def supported (n ℓ : ℕ) : Set (Vertex n ℓ) :=
  {v | ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2}

private theorem measurable_supported : MeasurableSet (supported n ℓ) := by
  unfold supported
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Icc

private theorem length_le_two {v : Vertex n ℓ} (hn : 0 < n) (hv : v ∈ supported n ℓ) :
    length (loadingVector v) ≤ 2 := by
  change length (vertexSignal v.1.1 v.2) ≤ 2
  rw [← graphX_eq,length,norm_dot]
  exact graphX_norm hn v.1.1 hv

/-- The deterministic matrix bounds, with the precise limiting signal.
The candidate need not be the generating triple. -/
theorem growing_path {e : Triple ℓ} {B₁ B₂ d D c : ℝ} {v : Vertex n ℓ}
    (hP : P.AtBoundary) (he : Eligible P.η P.η B₁ 4 d (fromTriple P.η e))
    (hv : v ∈ walkSuccess P (fun _ => P.η) B₁ B₂ 4 d D c) :
    let A := testMatrix P.η e (walkCutoff n B₂) v.1.2
    let H := normalized A
    let X := loadingVector v
    0 < Z A ∧
    |P.ν * form H X - overlap P e| ≤ growingK D c d * tolerance n ∧
    length (H *ᵥ X) + length (H^2 *ᵥ X) + (H^4).trace / n ≤ momentCap D (min d (4/2)) := by
  obtain ⟨hz,_,hs,_,hm⟩ := lemma18_bounds hv he he
  rw [hP.2,Real.sqrt_one,one_mul,← mul_assoc] at hs
  refine ⟨hz,hs.trans ?_,hm⟩
  rw [tolerance,neg_div]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold Path.scale; positivity)

/-- Both hypotheses of the growing-cutoff test, under an arbitrary
generating population at the boundary and the chosen candidate. -/
theorem growing_bounds {q : ℕ → ℕ} {a : ℕ} {e : Triple ℓ} {B₁ B₂ d D c r : ℝ}
    (hP : P.AtBoundary) (he : Eligible P.η P.η B₁ 4 d (fromTriple P.η e))
    (hw : WalkEstimate P B₁ B₂ d D c) (hr : |r| ≤ 1) (heq : overlap P e = r)
    (ha : LocalLaw.Aspect q a) :
    TestBounds q (fun n => walkCutoff n B₂) P.η e P.τ P.ν r (growingK D c d) 1 P.b := by
  let S := fun n => walkSuccess P (fun _ : Graph n => P.η) B₁ B₂ 4 d D c
  let G := fun n => S n ∩ supported n ℓ
  let : ∀ i, IsProbabilityMeasure (P.b i) := P.prob
  refine ⟨G,?_,?_⟩
  · have hlim := Path.scale_tendsto_zero.const_mul 95
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hw] with n hn
    obtain ⟨hp,hm,hg⟩ := hn
    let μ := vertexLaw n P.η P.τ P.b
    have : IsProbabilityMeasure μ := hp
    have hs : G n =ᵐ[μ] S n := by
      filter_upwards [vertexLaw_support (n := n) P.η P.τ P.support] with v hv
      exact ⟨fun h => h.1,fun h => ⟨h,hv⟩⟩
    change μ.real (G n)ᶜ ≤ _
    rw [probReal_compl_eq_one_sub (hm.inter measurable_supported),measureReal_congr hs]
    exact sub_le_comm.mp hg
  · have hb := growing_remainder (ℓ := ℓ) P.strength.le hr ha (growingK D c d)
      (momentCap D (min d (4/2)))
    filter_upwards [hw,hb,eventually_gt_atTop 0] with n hn hu hn'
    have hp : PathBounds P.η e (walkCutoff n B₂) P.ν r (growingK D c d) (G n) := by
      intro v hv
      obtain ⟨hz,hs,_⟩ := growing_path hP he hv.1
      rw [heq] at hs
      exact ⟨hz,hs⟩
    refine ⟨hn.2.1.inter measurable_supported,hp,hu hp ?_⟩
    exact fun v hv => ⟨length_le_two hn' hv.2,(growing_path hP he hv.1).2.2⟩

end GraphClustering.PairTest
end
