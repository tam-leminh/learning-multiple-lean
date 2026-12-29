module

public import GraphSearchBase

/-! The common fitted coordinates for graph profiles, and the list hypotheses in the
metric used for comparing cycle scores. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSearch

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle MatrixSearch GraphInputs

variable {ℓ m n p : ℕ} [NeZero ℓ] {F : Classes ℓ} {B₁ B₂ C K A l α δ : ℝ}
variable {P : Population ℓ} {ξ : Param ℓ} {g : Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}
variable {e : Triple ℓ}

theorem affinity_identity (S : Setup F B₁) (hP : P ∈ F.atLevel l)
    (hξ : InBox (F.δ/2) (F.R+1) ξ) (he : Valid ξ (F.weak/2) F.strong B₁ e) :
    affinity P ξ e = 1 - CandidateNet.gap P.η P.triple ξ e ^ 2 / 2 := by
  have h := norm_sub_sq_real (GraphInputs.image P.η P.triple) (GraphInputs.image ξ e)
  rw [image_gap (half_pos F.positive) (original F hP).box hξ S.upper
      (true_valid S hP).toAdmissible he.toAdmissible,
    true_unit S hP, image_unit (half_pos F.positive) hξ F.strong_lt S.upper he.toAdmissible] at h
  unfold affinity
  linarith

theorem true_summable (S : Setup F B₁) (hP : P ∈ F.atLevel l) :
    Summable fun i => Degree.profile P.η P.triple i ^ 2 :=
  (Degree.profile_sq_hasSum (half_pos F.positive) (original F hP).box F.strong_lt S.upper
    (true_valid S hP).toAdmissible).summable

omit [NeZero ℓ] in
theorem reverse_gap (P : Population ℓ) (ξ : Param ℓ) (e : Triple ℓ) :
    CandidateNet.gap P.η P.triple ξ e =
      difference (Degree.profile ξ e) (Degree.profile P.η P.triple) := by
  have h (u v : Coord → ℝ) : difference u v = difference v u :=
    congrArg Real.sqrt (tsum_congr fun i => by ring)
  exact h _ _

def factor (S : Setup F B₁) (g : Given) :=
  max 2 (max S.coverRate (countFactor ℓ g (S.V * 2)))

omit [NeZero ℓ] in
theorem factor_lower (S : Setup F B₁) (g : Given) : 2 ≤ factor S g := le_max_left _ _

omit [NeZero ℓ] in
theorem cover (hq : Quality S n P ξ g C l) {j : ℕ} (hj : j ≤ last l n) :
    ∃ e ∈ S.net n ξ g (supplied g P) j,
      CandidateNet.gap P.η P.triple ξ e ≤ factor S g / (2:ℝ)^j := by
  obtain ⟨e, he, h⟩ := hq.cover j hj
  refine ⟨e, he, h.trans ?_⟩
  rw [spacing, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right
    ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)

theorem count (hP : P ∈ F.atLevel l) (hq : Quality S n P ξ g C l)
    {j : ℕ} (hj : j ≤ searchHorizon n) {R : ℝ} (hR : 1 / (2:ℝ)^j ≤ R) :
    (((S.net n ξ g (supplied g P) j).filter fun e =>
      CandidateNet.gap P.η P.triple ξ e ≤ R).card : ℝ) ≤
      factor S g * (R / (1 / (2:ℝ)^j)) ^ dimension ℓ g := by
  rw [one_div] at hR ⊢
  have he : ∀ e : Triple ℓ, CandidateNet.gap P.η P.triple ξ e =
      difference (Degree.profile ξ e) (Degree.profile P.η P.triple) := reverse_gap _ _
  simp_rw [he]
  have h := hq.localCount j hj R hR _ (true_summable S hP)
  refine h.trans ?_
  have h₀ : 0 < R := (spacing_pos j).trans_le hR
  exact mul_le_mul_of_nonneg_right
    ((le_max_right _ _).trans (le_max_right _ _)) (by unfold spacing; positivity)

theorem noise_le_scale (D : ℝ) :
    ∀ᶠ n : ℕ in atTop, D * CandidateNet.noise n ≤ Path.scale n := by
  have h := (log_scale 1 (1/3) (by norm_num)).const_mul (D^2)
  simp only [Real.rpow_one, mul_zero] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_gt_atTop 0] with n hh hn
  have hs := scale_pos hn
  have hd : CandidateNet.noise n ^ 2 = log n / n := by
    rw [CandidateNet.noise, Real.sq_sqrt (div_nonneg (Real.log_natCast_nonneg _) (by positivity))]
  apply le_of_sq_le_sq _ hs.le
  apply le_of_mul_le_mul_right _ (show 0 < n * Path.scale n by positivity)
  calc
    _ = D^2 * (log n * Path.scale n) := by rw [mul_pow, hd]; field_simp
    _ ≤ 1 := hh
    _ = _ := by rw [← scale_cube hn]; ring

theorem scale_le_cutoff (hn : 0 < n) (ht : 1 ≤ clock l n) (hα : α < 1) :
    Path.scale n ≤ exp (-α * clock l n) := by
  refine (le_max_right _ _ : Path.scale n ≤ floorGap l n).trans ?_
  change floorGap l n ≤ _
  rw [← clock_id hn, exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)

omit [NeZero ℓ] in
theorem targetRate_pos (S : Setup F B₁) (hC : 1 ≤ C) : 0 < S.targetRate C :=
  mul_pos (mul_pos (zero_lt_one.trans_le S.control) (zero_lt_one.trans_le S.factor))
    (zero_lt_one.trans_le hC)

omit [NeZero ℓ] in
theorem far (hq : Quality S n P ξ g C l)
    (hfit : 2 * S.targetRate C * CandidateNet.noise n ≤ exp (-α * clock l n))
    {j : ℕ} (hj : j ≤ searchHorizon n) (he : e ∈ S.net n ξ g (supplied g P) j)
    (hbad : exp (-α * clock l n) < |Degree.covariance ξ e - P.covariance|) :
    exp (-α * clock l n) < 2 * S.targetRate C * CandidateNet.gap P.η P.triple ξ e := by
  linarith only [hfit, hbad, hq.target j hj e he]

end GraphClustering.GraphSearch
end
