module

public import GraphInputsTransport

/-! A little extra room below the path cutoff permits every valid entry
at the first fit to be tested at every study's fit. This includes the
generating triple, whether or not it occurs on the list. -/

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

omit [NeZero ℓ] in
theorem floorNorm_pos (F : Classes ℓ) : 0 < floorNorm F := by
  unfold floorNorm
  positivity

theorem cut_between (hB : B₁ < B₂) : B₁ < cut B₁ B₂ ∧ cut B₁ B₂ < B₂ := by
  unfold cut
  constructor <;> linarith

theorem eligible_eventually (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η ξ θ : Param ℓ, InBox (F.δ/2) (F.R+1) ξ →
    InBox (F.δ/2) (F.R+1) θ → dist ξ θ ≤ C * noise n →
    ∀ e : Triple ℓ, Valid ξ (F.weak/2) F.strong B₁ e →
      Path.Basis.Eligible η θ (cut B₁ B₂) 4 (floorNorm F) (Path.fromTriple θ e) ∧
      ‖image θ e - image ξ e‖ ≤ Path.scale n ∧ ‖image θ e‖ = 1 := by
  have hδ := half_pos F.positive
  have hR := (half_le_self F.positive.le).trans
    ((limits F).1.trans (le_add_of_nonneg_right zero_le_one))
  have hut := zero_le_one.trans S.control
  have ⟨hlo,hhi⟩ := cut_between hB
  obtain ⟨L,hL,ht⟩ := initial_transport (ℓ := ℓ) hδ hR F.strong_lt hB' S.control
  filter_upwards [eventually_gt_atTop (0:ℕ),
    noise_small (S.U*C) (sub_pos.mpr hlo),
    Path.fit_eventually zero_lt_one (half_pos (exp_pos (-(F.R+1)))) (L*C)]
    with n hn hgap hsize
  intro η ξ θ hξ hθ hd e he
  have hdist := S.stats ξ θ e e hξ hθ (he.dist_zero F.strong_lt) (he.dist_zero F.strong_lt)
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hdist
  have hs : |cg ξ * e.2.2^2 - cg θ * e.2.2^2| ≤ cut B₁ B₂ - B₁ := hdist.level.trans ((mul_le_mul_of_nonneg_left hd hut).trans
    (by rw [← mul_assoc]; exact hgap))
  have hc : cg θ * e.2.2^2 ≤ cut B₁ B₂ := by
    linarith only [(abs_le.mp hs).1,he.subcritical]
  have he' : Admissible ξ F.strong B₂ e :=
    { he.toAdmissible with subcritical := he.subcritical.trans hB.le }
  have hnorm : exp (-(F.R+1)) ≤ ‖initial ξ e‖ :=
    (rawNorm_lower hδ hξ F.strong_lt hB' he').trans_eq (norm_raw hδ hξ hB' he').symm
  have herr : ‖initial ξ e - initial θ e‖ ≤ exp (-(F.R+1))/2 * Path.scale n := by
    refine (ht _ _ _ hξ hθ he' (hc.trans hhi.le) hdist.mass).trans ?_
    refine (mul_le_mul_of_nonneg_left hd hL.le).trans ?_
    rw [← mul_assoc]
    exact hsize.1
  obtain ⟨hpos,hclose⟩ := normalize_error (exp_pos _) (Replicate.scale_pos hn).le
    (Replicate.scale_upper hn) hnorm herr
  have hk := (fixed_of_admissible he').controlled hδ hθ F.strong_lt hc
  refine ⟨⟨⟨hk.g_le,hk.h_le,hk.t_le⟩,?_,?_⟩,hclose,
    Path.profile_unit _ ((half_pos (exp_pos _)).trans_le hpos)⟩
  · rw [floorNorm, show 2 * (exp (-(F.R+1))/4) = exp (-(F.R+1))/2 by ring]
    exact hpos
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hc

structure Linked (F : Classes ℓ) (B₁ B₂ : ℝ) (P : Population ℓ) (ξ : Param ℓ)
    (v : Vertex n ℓ) : Prop where
  eligible : ∀ e η, Entry F B₁ P ξ η e →
    Path.Basis.Eligible P.η (fit F v.1.2.1) (cut B₁ B₂) 4 (floorNorm F)
      (Path.fromTriple (fit F v.1.2.1) e)
  close : ∀ e η, Entry F B₁ P ξ η e →
    ‖image (fit F v.1.2.1) e - image η e‖ ≤ Path.scale n
  localUnit : ∀ e η, Entry F B₁ P ξ η e → ‖image (fit F v.1.2.1) e‖ = 1
  unit : ∀ e η, Entry F B₁ P ξ η e → ‖image η e‖ = 1

theorem linked_eventually (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (C T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l →
    ∀ ξ : Param ℓ, InBox (F.δ/2) (F.R+1) ξ → dist ξ P.η ≤ T * noise n →
    ∀ (v : Vertex n ℓ) (D c : ℝ), v ∈ Good F B₁ B₂ D c C P → Linked F B₁ B₂ P ξ v := by
  filter_upwards [eligible_eventually S hB hB' (T+C),eligible_eventually S hB hB' C,
    eventually_gt_atTop 0] with n hpair hsingle hn
  intro P l hP ξ hξ hd v D c hv
  let θ := fit F v.1.2.1
  have hθ := fit_box F hn v.1.2.1
  have hl : dist P.η θ ≤ C * noise n := by
    rw [dist_comm]
    exact (paramDistance_bounds _ _).1.trans hv.2
  have hh : dist ξ θ ≤ (T+C) * noise n := by
    rw [add_mul]
    exact (dist_triangle ξ P.η θ).trans (add_le_add hd hl)
  have hu (e : Triple ℓ) (η : Param ℓ) (he : Entry F B₁ P ξ η e) :
      Path.Basis.Eligible P.η θ (cut B₁ B₂) 4 (floorNorm F) (Path.fromTriple θ e) ∧
      ‖image θ e - image η e‖ ≤ Path.scale n ∧ ‖image θ e‖ = 1 := by
    rcases he with ⟨rfl,rfl⟩ | ⟨rfl,he⟩
    · exact hsingle _ _ _ (original F hP).box hθ hl _ (true_valid S hP)
    · exact hpair _ _ _ hξ hθ hh _ he
  refine ⟨fun e η he => (hu e η he).1, fun e η he => (hu e η he).2.1,
    fun e η he => (hu e η he).2.2, ?_⟩
  rintro e η (⟨rfl,rfl⟩ | ⟨rfl,he⟩)
  · exact true_unit S hP
  · exact image_unit (half_pos F.positive) hξ F.strong_lt S.upper he.toAdmissible

open MeasureTheory in
theorem good_law (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    {r : ℝ} (hr : 0 < r) :
    ∃ C D c W : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧ 0 < W ∧
    ∀ᶠ n : ℕ in atTop, ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → l ≤ 2 →
      let law := Path.Basis.walkLaw (n := n) P (fit F)
      IsProbabilityMeasure law ∧
      MeasurableSet (Good (n := n) F B₁ B₂ D c C P) ∧
      1 - W * (n:ℝ)^(-r) ≤ law.real (Good F B₁ B₂ D c C P) := by
  have hbox : {η : Param ℓ | InBox F.δ F.R η}.Nonempty :=
    F.nonempty.mono fun _ hη => F.box _ hη
  obtain ⟨A,_,_,hfit⟩ := UniformFit.fit_joint F.positive (limits F).1 hbox
  obtain ⟨hl,hu⟩ := cut_between hB
  obtain ⟨C,D,c,hC,hD,hc,hmain⟩ := hfit F.limit (cut B₁ B₂) B₂ (1-F.strong) 4
    (floorNorm F) 2 r (limits F).2.2.le (S.lower.trans hl) hu hB' (sub_pos.mpr F.strong_lt)
      (by norm_num) (floorNorm_pos F) hr
  refine ⟨C,D,c,2*C + A * √95,hC,hD,hc,by positivity,?_⟩
  filter_upwards [hmain] with n hn
  intro P l hP hl
  have hp := original F hP
  exact hn P (F.box _ hP.1) (by linarith [hp.strong]) hp.level (hP.2.2.trans_le hl)

end GraphClustering.GraphInputs
end
