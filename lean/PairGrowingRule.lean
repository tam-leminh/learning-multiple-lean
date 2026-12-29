module

public import PairGrowingWalk

/-! The common-degree rule of Proposition 3 at the prescribed growing path and score cutoffs. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.PairTest

variable {ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {q : ℕ → ℕ} {a : ℕ}

omit [NeZero ℓ] in
private theorem overlap_first (h : 0 < ‖profileVector P‖) : overlap P P.triple = 1 := by
  change ⟪Path.profile (profileVector P), Path.profile (profileVector P)⟫ = 1
  rw [real_inner_self_eq_norm_sq, Path.profile_unit _ h, one_pow]

private theorem overlap_second {δ R B τ : ℝ} {e : Triple ℓ}
    (hδ : 0 < δ) (hQ : InBox δ R Q.η) (hB : B < 1)
    (hf : Admissible Q.η τ B Q.triple) (he : Admissible Q.η τ B e) :
    overlap Q e = ∑' i, Degree.profile Q.η Q.triple i * Degree.profile Q.η e i := by
  rw [overlap,profileVector,vector_triple hδ hQ hB hf,vector_triple hδ hQ hB he,lp.inner_eq_tsum]
  exact tsum_congr fun i => by simp [Path.profile_lift,mul_comm]

private theorem feature_lower (h : LocalLaw.Aspect q a) :
    ∀ᶠ n in atTop, (1/((a:ℝ)+1)) * n ≤ (q n : ℝ) := by
  filter_upwards [h] with n hn
  rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  have hb : (n:ℝ) ≤ a * (q n:ℝ) := by exact_mod_cast hn.1
  nlinarith [Nat.cast_nonneg (α := ℝ) (q n)]

/-- The same constants in Lemma 18 apply to the first law's
candidate under either generating law. -/
private theorem two_walk_estimates {δ R B₁ B₂ : ℝ}
    (hδ : 0 < δ) (hp : InBox δ R P.η) (hq : InBox δ R Q.η)
    (hP : P.AtBoundary) (hQ : Q.AtBoundary)
    (h₁ : max P.B Q.B < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    {d : ℝ} (hd : 0 < d) :
    ∃ D c, WalkEstimate P B₁ B₂ d D c ∧ WalkEstimate Q B₁ B₂ d D c := by
  have hR := (hp.rate 0).trans (hp.rate_le 0)
  have h₀ : 0 ≤ max P.B Q.B :=
    le_trans (mul_nonneg (mul_nonneg P.degree_pos.le (sq_nonneg _))
      (sum_nonneg (fun i _ => mul_nonneg (P.positive i).le (sq_nonneg _)))) (le_max_left _ _)
  let ρ := 1 - max |P.τ| |Q.τ|
  have hρ : 0 < ρ := sub_pos.mpr (max_lt P.interaction Q.interaction)
  obtain ⟨D,c,_,_,hw⟩ := lemma18_true (ℓ := ℓ) hδ hR (max P.B Q.B) B₁ B₂ ρ 4 d 1 (1/3)
    h₀ h₁ h₂ hB hρ (by norm_num) hd (by norm_num)
  have ht : 1-ρ = max |P.τ| |Q.τ| := sub_sub_cancel _ _
  rw [ht] at hw
  exact ⟨D,c,hw.mono (fun _ h => h P hp (le_max_left _ _) (le_max_left _ _) hP.2.le),
    hw.mono (fun _ h => h Q hq (le_max_right _ _) (le_max_right _ _) hQ.2.le)⟩

/-- Case 2 of Proposition 3 using exactly the growing orders in the
paper. The test uses the first law for the candidate and selects it when
normalization succeeds and the score is strictly above half the clock. -/
theorem growing_rule (hP : P.AtBoundary) (hQ : Q.AtBoundary)
    (heq : P.η = Q.η) (hne : P.covariance ≠ Q.covariance)
    (ha : LocalLaw.Aspect q a) {B₂ : ℝ} (h₀ : max P.B Q.B < B₂) (hB : B₂ < 1) :
    let E := fun n => (pathRule n (q n) P.η P.triple (walkCutoff n B₂)).accept n
    Tendsto (fun n => (PairTest.network n (q n) P.η P.τ P.ν P.b).real (E n)ᶜ) atTop (𝓝 0) ∧
    Tendsto (fun n => (PairTest.network n (q n) Q.η Q.τ Q.ν Q.b).real (E n)) atTop (𝓝 0) := by
  obtain ⟨δ,R,hδ,hp,hq⟩ := P.common_box Q
  obtain ⟨B₁,h₁,h₂⟩ := exists_between h₀
  have ht := max_lt P.interaction Q.interaction
  have hb := max_lt hP.1 hQ.1
  have he := P.moments.admissible hδ hp (le_max_left |P.τ| |Q.τ|)
    (P.graph_level.le.trans (le_max_left P.B Q.B))
  have hf := Q.moments.admissible hδ hq (le_max_right |P.τ| |Q.τ|)
    (Q.graph_level.le.trans (le_max_right P.B Q.B))
  have hpos : 0 < ‖profileVector P‖ :=
    (generating_calibration P hδ hp P.interaction le_rfl hP.1 le_rfl hP.2.le).1
  let d := ‖profileVector P‖/2
  have hd : 0 < d := half_pos hpos
  have hel : Eligible P.η P.η B₁ 4 d (fromTriple P.η P.triple) := by
    have h := fromTriple_controlled hδ hp ht.le (le_refl 4) he
    refine ⟨⟨h.g_le,h.h_le,h.t_le⟩, (show 2*d ≤ ‖profileVector P‖ by unfold d; linarith), ?_⟩
    rw [min_self]
    exact h.subcritical.trans h₁.le
  have hel' : Eligible Q.η Q.η B₁ 4 d (fromTriple Q.η P.triple) := heq ▸ hel
  obtain ⟨D,c,hwp,hwq⟩ := two_walk_estimates hδ hp hq hP hQ h₁ h₂ hB hd
  have h₁' := growing_bounds hP hel hwp (by simp : |(1:ℝ)| ≤ 1) (overlap_first hpos) ha
  rw [← P.covariance_eq,← Q.covariance_eq,← heq] at hne
  have hq' := hf
  rw [← heq] at hq'
  have hr := profile_overlap_strict hδ hp ht hb hq' he hne.symm
  have hne' := ((abs_of_pos hr.1).le.trans hr.2.le)
  have hr' := overlap_second hδ hq hb hf (e := P.triple) (heq ▸ he)
  rw [← heq] at hr'
  have h₂' := growing_bounds hQ hel' hwq hne' hr' ha
  rw [← heq] at h₂' ⊢
  have result := consistent_network (e := P.triple) (e' := Q.triple) (η := P.η)
    (ν := P.ν) (ν' := Q.ν) (K := growingK D c d) (C := 1) (L := fun n => walkCutoff n B₂)
    (p := q) (b := P.b) (b' := Q.b) (c := 1/((a:ℝ)+1)) hδ hp ht hb he hq' hne P.strength.le Q.strength.le
    (by positivity) (feature_lower ha) (le_max_left _ _) zero_le_one h₁' h₂'
  exact result

end GraphClustering.PairTest
end
