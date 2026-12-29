module

public import CycleSharpEstimate
public import CycleDiagMoments
public import CycleDiagTV
public import CycleDiagUniform
public import CycleGaussianLaw

/-! Lemma 22 via the excess-length estimate (70). The cutoff and constants are uniform over all
deterministic choices made before the product Gaussian noise is sampled. -/

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.Cycle.Sharp
noncomputable section

open Diag Multi ProbabilityTheory Filter Topology

/-- The coefficient bound also controls the ℓ¹ norm of a sparse contrast.
The exponential controls all powers of the translated mean. -/
def scoreConstant (C : ℝ) := Diag.sharpConstant (max (exp C) (C^2))

/-- Equations (57)–(60) with the exact mean and the Gaussian law of every
projection of the comparison vector. A single threshold in n will apply
to all these assertions and all choices of the data. -/
structure ScoreBounds {I σ κ : Type} [Fintype I] [DecidableEq I]
    [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
    {n : ℕ} (M : ℕ) (C C₀ L : ℝ) (A : I → Coordinate (Fin n) κ) (s : I → σ) : Prop where
  mean : ∀ i, ∀ k ∈ Icc 3 M,
    (∫ z, cycle k (A i).H (noiseMatrix z + (A i).offset) ∂noise (Fin n × κ)) =
      (A i).level ^ k
  mixed : ∀ i, ∀ h : ℕ, Even h → 2 ≤ h → (h:ℝ) ≤ C₀ * log n →
    (∫ z, |(A i).centered M z - weightedScore M (A i).c (A i).H (noiseMatrix z)|^h
      ∂noise (Fin n × κ)) ≤
      2 * (scoreConstant C * (h:ℝ)^5 * cycleError M n L)^(h/2)
  tails : ∀ (b : I → ℝ), ((univ.filter fun i => b i ≠ 0).card : ℝ) ≤ C →
    (∀ i, |b i| ≤ C) → ∀ v y sign : ℝ, max 1 (comparisonVar M A s b) ≤ v →
    |sign| = 1 → 0 ≤ y →
    (y^2 / v ≤ C₀ * log n →
      (Measure.pi (fun _ : σ => noise (Fin n × κ))).real
        {z | y ≤ sign * signedSum M A s b z} ≤
        2 * exp (3/2) * exp (-(y^2)/(2*v))) ∧
    (y ≤ C₀ * log n →
      (Measure.pi (fun _ : σ => noise (Fin n × κ))).real
        {z | y ≤ sign * signedSum M A s b z} ≤
        2 * exp (3/2) * exp (v/2-y))
  normal : ∀ b : I → ℝ,
    (noise (comparisonIndex (Fin n) σ M)).map (fun z => ∑ i, b i * comparisonGaussian M A s z i) =
      gaussianReal 0 (comparisonVar M A s b).toNNReal
  smooth : ∀ η : ℝ, 0 < η →
    eventTV (smoothLaw ((noise (σ × Fin n × κ)).map (pureScore M A s)) η)
      (smoothLaw ((noise (comparisonIndex (Fin n) σ M)).map (comparisonGaussian M A s)) η) ≤
      (4 * scoreConstant C * 4^5 * cycleError M n L) * (Fintype.card I : ℝ)^2 / η^2

variable {C C₀ : ℝ} {M : ℕ → ℕ} {L : ℕ → ℝ}

/-- L may be any eventually positive scale at least one. -/
theorem lemma22_uniform (hC : 1 ≤ C) (hC₀ : 0 < C₀)
    (ha : Tendsto (fun n => cycleError (M n) n (L n) * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ L n →
      ∀ {I σ κ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
        [Fintype κ] [DecidableEq κ] [Nonempty κ]
        (A : I → Coordinate (Fin n) κ) (s : I → σ),
        Aspect (Fin n) κ C → (∀ i, Hyp (M n) C (L n) (A i)) →
        ScoreBounds (M n) C C₀ (L n) A s := by
  let B := max (exp C) (C^2)
  let D := scoreConstant C
  let a := fun n => cycleError (M n) n (L n)
  have hB : 1 ≤ B := (one_le_exp_iff.mpr (zero_le_one.trans hC)).trans (le_max_left _ _)
  have hD : 0 ≤ D := sharpConstant_nonneg hB
  have he : Estimate B D := sharpEstimate hB
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (tendsto_log_atTop.eventually (eventually_ge_atTop 1))
  have hs := ha.const_mul (D * (2*C₀ + 4)^5)
  rw [mul_zero] at hs
  filter_upwards [eventually_gt_atTop 0, hl, ha.eventually_le_const zero_lt_one,
    hs.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    score_tails_of_moments (show 0 ≤ 8*D by positivity) hC₀ ha] with n hn hlog ha' hs' ht
  intro hL I σ κ _ _ _ _ _ _ _ A s har hA
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : IsProbabilityMeasure (noise (Fin n × κ)) := by unfold noise; infer_instance
  have ha0 : 0 ≤ a n := by unfold a cycleError; positivity
  have ha1 : a n ≤ 1 :=
    (le_mul_of_one_le_right ha0 (one_le_pow₀ hlog)).trans ha'
  have ha2 : cycleError (M n) (Fintype.card (Fin n)) (L n) ≤ 1 := by
    simpa only [Fintype.card_fin] using ha1
  have hs2 (t : ℝ) (h₁ : 0 ≤ t) (h₂ : t ≤ (2*C₀+4) * log n) :
      D * t^5 * cycleError (M n) (Fintype.card (Fin n)) (L n) ≤ 1/2 := by
    rw [Fintype.card_fin]
    change D * t^5 * a n ≤ 1/2
    calc
      _ ≤ D * ((2*C₀+4) * log n)^5 * a n := by gcongr
      _ = D * (2*C₀+4)^5 * (a n * (log n)^5) := by ring
      _ ≤ _ := hs'
  have har' : Aspect (Fin n) κ B := har.exp.mono (le_max_left _ _)
  have hb (i) : Bounds (M n) B (L n) (A i) :=
    ((hA i).bounds hC hL ha2).mono (le_max_left _ _) hL
  have hlog0 : 0 ≤ log n := zero_le_one.trans hlog
  refine ⟨?_, ?_, ?_, comparisonGaussian_law _ _ _, ?_⟩
  · intro i k hk
    exact cycle_mean _ (A i).strength _ _
      (lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hk).1)
  · intro i h hh hh' hhlog
    obtain ⟨j,hj⟩ := hh
    rw [← two_mul] at hj
    subst h
    have hm := he.mixed hB hD (A i) hL har' (hb i) (by omega : 0 < j) ha2
      (hs2 _ (by positivity) (hhlog.trans
        (mul_le_mul_of_nonneg_right (by linarith) hlog0)))
    simpa only [Fintype.card_fin, show 2*j/2 = j by omega] using hm
  · intro b hc hw v y sign hv hsign hy
    have hm := he.moments hB hD A s b hL har' hb ha2
      (hs2 (2*C₀*log n) (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hlog0))
      ((l1_bound b hC hc hw).trans (le_max_right _ _)) hv
    rw [Fintype.card_fin] at hm
    exact ht (P := Measure.pi (fun _ : σ => noise (Fin n × κ)))
      (S := signedSum (M n) A s b) ha0 (max_le_iff.mp hv).1 hm hsign hy
  · intro η hη
    have hs4 := hs2 4 (by norm_num) (by nlinarith)
    simpa only [Fintype.card_fin] using he.smooth_tv hB hD A s hL har' hb ha2 hs4 hη

/-- Lemma 22 with the logarithmic envelope of (54) and no further
hypotheses on the Gaussian pairing sums. -/
theorem lemma22 {α : ℝ} (hC : 1 ≤ C) (hC₀ : 0 < C₀) (hα : 0 ≤ α)
    (ha : Tendsto (fun n => cycleError (M n) n ((log n)^α) * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop,
      ∀ {I σ κ : Type} [Fintype I] [DecidableEq I] [Fintype σ] [DecidableEq σ]
        [Fintype κ] [DecidableEq κ] [Nonempty κ]
        (A : I → Coordinate (Fin n) κ) (s : I → σ),
        Aspect (Fin n) κ C → (∀ i, Hyp (M n) C ((log n)^α) (A i)) →
        ScoreBounds (M n) C C₀ ((log n)^α) A s := by
  filter_upwards [lemma22_uniform (L := fun n => (log n)^α) hC hC₀ ha,
    tendsto_natCast_atTop_atTop.eventually
      (tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with n h hn
  exact h (Real.one_le_rpow hn hα)

end
end GraphClustering.Cycle.Sharp
