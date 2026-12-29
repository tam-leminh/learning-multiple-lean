module

public import GraphInputsProfile

/-! The fitted degree-law grid for the attenuated search. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace Classical Topology
namespace GraphClustering.TrialSearch

open Degree LocalLaw CandidateNet Inference PairTest GraphInputs

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ} {ξ : Param ℓ}
    {B₁ B₂ C D c l b Λ K r σ : ℝ} {e : Triple ℓ} {i : Index ℓ n}

def raw (i : Index ℓ n) : Triple ℓ := grid (fun _ => false) ⟨0, 0, 0⟩ i

def candidate (ξ : Param ℓ) (i : Index ℓ n) := adjust ξ (raw i)

def keep (F : Classes ℓ) (B₁ : ℝ) (ξ : Param ℓ) (i : Index ℓ n) : Prop :=
  1/2 ≤ massQ ξ (raw i) ∧ (∀ j, (raw i).2.1 j ≤ √2) ∧
    Valid ξ (F.weak/2) F.strong B₁ (candidate ξ i)

omit [NeZero ℓ] in
theorem keep.valid (hi : keep F B₁ ξ i) : Valid ξ (F.weak/2) F.strong B₁ (candidate ξ i) :=
  hi.2.2

omit [NeZero ℓ] in
/-- Rounding towards the moment cone and then normalizing at the fitted law
gives an available candidate, uniformly over the generating populations. -/
theorem grid_near (S : Setup F B₁) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l →
    ∀ ξ : Param ℓ, InBox (F.δ/2) (F.R+1) ξ → dist ξ P.η ≤ C * noise n →
    ∃ i : Index ℓ n, keep F B₁ ξ i ∧ gap P.η P.triple ξ (candidate ξ i) ≤ Path.scale n := by
  let T := max C 1
  have hU := zero_le_one.trans S.control
  have hV := zero_le_one.trans S.factor
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop 1),
    noise_small T (half_pos F.weak_pos), noise_small (S.U*T) (by norm_num : (0:ℝ) < 1/4),
    noise_small (S.U*T) (sub_pos.mpr S.lower),
    Path.fit_eventually zero_lt_one zero_lt_one (S.V*(4*S.U+1)*T)]
    with n hn hlog hsm hma hl hsize
  intro P l hP ξ hξ hd
  have hno : 0 ≤ noise n := sqrt_nonneg _
  have hmesh := (noise_range hn hlog).1.trans
    (le_mul_of_one_le_left hno (show 1 ≤ T from le_max_right _ _))
  have hclose : Close n P ξ (F.weak/2) F.limit B₁ S.U (T * noise n) :=
    ⟨hn,hmesh,hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hno),hsm,
      by rw [← mul_assoc]; exact hma, by rw [← mul_assoc]; exact hl⟩
  have hv := true_valid S hP
  have hp := original F hP
  obtain ⟨i, hw, hτ, hi⟩ := rounded (P := P) hn (fun _ => false) hv.toAdmissible
  change Raw (raw i) at hw
  obtain ⟨hm, hf, hfd⟩ :=
    hclose.adjust hp (S.range hξ) S.lower.le hU S.stats hw hτ (hi.trans hmesh)
  refine ⟨i, ⟨hm, fun j => le_sqrt_of_sq_le ((hw.r_sq_le j).trans (hw.q_le j)), hf⟩, ?_⟩
  have ha := (S.profiles _ _ _ _ hp.box hξ hv hf).1
  rw [dist_comm] at ha
  refine ha.trans ((mul_le_mul_of_nonneg_left hfd hV).trans ?_)
  rw [← mul_assoc, ← mul_assoc]
  exact hsize.1.trans_eq (one_mul _)

theorem gap_affinity (S : Setup F B₁) (hP : P ∈ F.atLevel l)
    (hξ : InBox (F.δ/2) (F.R+1) ξ) (he : Valid ξ (F.weak/2) F.strong B₁ e) :
    affinity P ξ e = 1 - gap P.η P.triple ξ e ^ 2 / 2 := by
  rw [← image_gap (half_pos F.positive) (original F hP).box hξ S.upper
    (true_valid S hP).toAdmissible he.toAdmissible, norm_sub_sq_real,
    true_unit S hP, image_unit (half_pos F.positive) hξ F.strong_lt S.upper he.toAdmissible]
  unfold affinity
  ring

end GraphClustering.TrialSearch
end
