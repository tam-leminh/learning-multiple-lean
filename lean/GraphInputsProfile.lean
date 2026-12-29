module

public import GraphInputsBase

/-! The common list metric is exactly Hilbert distance. A nearby valid
triple at the first fit supplies a uniform positive lower bound for
the inner products with the generating profile. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GraphInputs

open Degree LocalLaw PairTest CandidateNet Inference Real Matrix
open scoped RealInnerProductSpace Classical

variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {δ R τ B B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}

theorem norm_raw (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) :
    ‖Path.vector η (Path.fromTriple η e)‖ = rawNorm η e := by
  rw [Path.vector_triple hδ hη hB he, Path.lift_norm]
  rfl

theorem image_unit (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1)
    (hB : B < 1) (he : Admissible η τ B e) : ‖image η e‖ = 1 := by
  apply Path.profile_unit
  rw [norm_raw hδ hη hB he]
  exact rawNorm_pos hδ hη hτ hB he

theorem image_eval (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : Admissible η τ B e) (i : Coord) : image η e i = Degree.profile η e i := by
  rw [image, Path.vector_triple hδ hη hB he, Path.profile_lift]

theorem image_gap (hδ : 0 < δ) (hη : InBox δ R η) (hξ : InBox δ R ξ) (hB : B < 1)
    (he : Admissible η τ B e) (hf : Admissible ξ τ B f) :
    ‖image η e - image ξ f‖ = gap η e ξ f := by
  conv_lhs => rw [← sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.inner_apply, sq, image_eval hδ hη hB he,
    image_eval hδ hξ hB hf, gap, difference]

theorem image_inner (hδ : 0 < δ) (hη : InBox δ R η) (hξ : InBox δ R ξ) (hB : B < 1)
    (he : Admissible η τ B e) (hf : Admissible ξ τ B f) :
    ⟪image η e, image ξ f⟫ = ∑' i, Degree.profile η e i * Degree.profile ξ f i := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  rw [Real.inner_apply, image_eval hδ hη hB he, image_eval hδ hξ hB hf]

omit [NeZero ℓ] in
theorem true_valid (S : Setup F B₁) (hP : P ∈ F.atLevel l) :
    Valid P.η (F.weak/2) F.strong B₁ P.triple :=
  (original F hP).valid (half_pos F.positive) (half_pos F.weak_pos) S.lower.le

theorem true_unit (S : Setup F B₁) (hP : P ∈ F.atLevel l) : ‖image P.η P.triple‖ = 1 :=
  image_unit (half_pos F.positive) (original F hP).box F.strong_lt S.upper
    (true_valid S hP).toAdmissible

theorem affinity_abs (S : Setup F B₁) (hP : P ∈ F.atLevel l)
    (hξ : InBox (F.δ/2) (F.R+1) ξ) (he : Valid ξ (F.weak/2) F.strong B₁ e) :
    |affinity P ξ e| ≤ 1 := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [true_unit S hP, image_unit (half_pos F.positive) hξ F.strong_lt S.upper he.toAdmissible,
    one_mul]

theorem noise_small (a : ℝ) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, a * noise n ≤ t := by
  have h := noise_zero.const_mul a
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds ht)

theorem affinity_eventually (S : Setup F B₁) :
    ∃ c : ℝ, 0 < c ∧ ∀ C : ℝ, ∀ᶠ n in atTop,
      ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l →
      ∀ ξ : Param ℓ, InBox (F.δ/2) (F.R+1) ξ → dist ξ P.η ≤ C * noise n →
      ∀ e : Triple ℓ, Valid ξ (F.weak/2) F.strong B₁ e → c ≤ affinity P ξ e := by
  have hδ := half_pos F.positive
  have hR := (half_le_self F.positive.le).trans
    ((limits F).1.trans (le_add_of_nonneg_right zero_le_one))
  have ht := (half_le_self F.weak_pos.le).trans (limits F).2.1.le
  obtain ⟨b,hb,hmin⟩ := (profile_geometry (ℓ := ℓ) hδ hR (half_pos F.weak_pos)
    ht F.strong_lt S.upper).2
  refine ⟨b/2,half_pos hb,fun C => ?_⟩
  let C' := max C 1
  have hU := zero_le_one.trans S.control
  have hV := zero_le_one.trans S.factor
  filter_upwards [eventually_gt_atTop (0:ℕ),
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop 1),
    noise_small C' (half_pos F.weak_pos), noise_small (S.U * C') (by norm_num : (0:ℝ) < 1/4),
    noise_small (S.U * C') (sub_pos.mpr S.lower),
    noise_small (S.V * (4*S.U+1) * C') (half_pos hb)] with n hn hlog hsm hma hl hyv
  intro P l hP ξ hξ hd e he
  have hno : 0 ≤ noise n := sqrt_nonneg _
  have hmesh := (noise_range hn hlog).1.trans
    (le_mul_of_one_le_left hno (show 1 ≤ C' from le_max_right _ _))
  have hclose : Close n P ξ (F.weak/2) F.limit B₁ S.U (C' * noise n) :=
    ⟨hn,hmesh,hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hno),hsm,
      by rw [← mul_assoc]; exact hma, by rw [← mul_assoc]; exact hl⟩
  have hv := true_valid S hP
  have hp := original F hP
  obtain ⟨i,hw,hτ,hi⟩ := rounded (P := P) hn (fun _ => false) hv.toAdmissible
  obtain ⟨_,hf,hfd⟩ := hclose.adjust hp (S.range hξ) S.lower.le hU S.stats hw hτ (hi.trans hmesh)
  have ha := (S.profiles _ _ _ _ hξ hp.box hf hv).1
  have hm := (ha.trans (mul_le_mul_of_nonneg_left hfd hV)).trans
    (by rw [← mul_assoc,← mul_assoc]; exact hyv : _ ≤ b/2)
  rw [← image_gap hδ hξ hp.box S.upper hf.toAdmissible hv.toAdmissible] at hm
  have he' := image_unit hδ hξ F.strong_lt S.upper he.toAdmissible
  have hmin' := hmin ξ hξ _ _ hf.toAdmissible he.toAdmissible
  rw [← image_inner hδ hξ hξ S.upper hf.toAdmissible he.toAdmissible] at hmin'
  have hx := (abs_real_inner_le_norm _ (image ξ e)).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  rw [he',mul_one] at hx
  rw [inner_sub_left] at hx
  unfold affinity
  linarith only [hmin', (abs_le.mp hx).2]

end GraphClustering.GraphInputs
end
