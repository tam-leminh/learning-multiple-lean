module

public import GraphInputsBlend
public import GraphInputsProfile

/-! Lipschitz change of degree law while keeping the trial triple fixed.
This argument does not assume that a triple of mean one at the first
fit still has mean one at a different study's fit. -/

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

variable {U L a : ℝ}

private theorem initial_dist (hδ : 0 < δ) (hη : InBox δ R η) (hξ : InBox δ R ξ)
    (hB : B < 1) (he : Admissible η τ B e) (hf : Admissible ξ τ B f) :
    ‖initial η e - initial ξ f‖ = √(∑' i, (Degree.raw η e i - Degree.raw ξ f i)^2) := by
  rw [initial, initial, Path.vector_triple hδ hη hB he, Path.vector_triple hδ hξ hB hf]
  conv_lhs => rw [← sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  simp only [FunLike.coe_sub, Pi.sub_apply, Real.inner_apply, sq]
  rfl

omit [NeZero ℓ] in
private theorem blend_dist (hU : 1 ≤ U)
    (hd : |massQ η e - massQ ξ e| ≤ U * dist η ξ) (ha : |a| ≤ 1) :
    dist (η,blend η e a) (ξ,blend ξ e a) ≤ U * dist η ξ := by
  have hl := le_mul_of_one_le_left (dist_nonneg (x := η) (y := ξ)) hU
  have hu := dist_nonneg.trans hl
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le hl (max_le ?_ ?_)
  · apply (dist_pi_le_iff hu).mpr
    intro i
    rw [Real.dist_eq]
    have hs := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at hs
    simp only [blend]
    rw [show 1 + (e.1 i - massQ η e) * (a^2/64) - (1 + (e.1 i - massQ ξ e) * (a^2/64)) =
        (massQ ξ e - massQ η e) * (a^2/64) by ring, abs_mul, abs_sub_comm,
      abs_of_nonneg (by positivity : 0 ≤ a^2/64)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : a^2 / 64 ≤ 1)).trans hd
  · simpa only [blend,dist_self, Prod.dist_eq] using hu

private theorem raw_change (hδ : 0 < δ) (hR : δ ≤ R) (hτ : τ < 1) (hB : B < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ (η ξ : Param ℓ) (e f : Triple ℓ),
      InBox δ R η → InBox δ R ξ → Admissible η τ B e → Admissible ξ τ B f →
      ‖initial η e - initial ξ f‖ ≤ L * dist (η,e) (ξ,f) := by
  obtain ⟨L,hL,h⟩ := raw_lipschitz (ℓ := ℓ) hδ hR hτ hB
  refine ⟨L,hL,fun η ξ e f hη hξ he hf => ?_⟩
  rw [initial_dist hδ hη hξ hB he hf]
  exact h _ _ _ _ hη hξ he hf

private theorem four_diff (x y z x' y' z' : Path.Space)
    (hx : ‖x-x'‖ ≤ a) (hy : ‖y-y'‖ ≤ a) (hz : ‖z-z'‖ ≤ a) :
    ‖(32:ℝ) • (x+y-(2:ℝ) • z) - (32:ℝ) • (x'+y'-(2:ℝ) • z')‖ ≤ 128 * a := by
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 32),
    sub_sub_sub_comm, add_sub_add_comm, ← smul_sub]
  have ht := (norm_sub_le _ ((2:ℝ) • (z-z'))).trans
    (add_le_add_left ((norm_add_le _ _).trans (add_le_add hx hy)) _)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith only [ht,hz]

theorem initial_transport (hδ : 0 < δ) (hR : δ ≤ R) (hτ : τ < 1) (hB : B < 1)
    (hU : 1 ≤ U) :
    ∃ L : ℝ, 0 < L ∧ ∀ (η ξ : Param ℓ) (e : Triple ℓ),
      InBox δ R η → InBox δ R ξ → Admissible η τ B e →
      cg ξ * e.2.2^2 ≤ B → |massQ η e - massQ ξ e| ≤ U * dist η ξ →
      ‖initial η e - initial ξ e‖ ≤ L * dist η ξ := by
  obtain ⟨L,hL,hlip⟩ := raw_change (ℓ := ℓ) hδ hR hτ hB
  let T := √(16 + R*16/(1-B))
  have ht : 0 ≤ T := sqrt_nonneg _
  have hu : 0 < U := zero_lt_one.trans_le hU
  refine ⟨128 * L * U + (U*T + 4*L), by positivity, ?_⟩
  intro η ξ e hη hξ he hlevel hmass
  have hf := fixed_of_admissible he
  have hdiff (a : ℝ) (ha : |a| ≤ 1) :
      ‖initial η (blend η e a) - initial ξ (blend ξ e a)‖ ≤ L * (U * dist η ξ) :=
    (hlip η ξ _ _ hη hξ (hf.blend_admissible hδ hη he.subcritical ha)
      (hf.blend_admissible hδ hξ hlevel ha)).trans
      (mul_le_mul_of_nonneg_left (blend_dist hU hmass ha) hL.le)
  have h₁ := four_diff _ _ _ _ _ _ (hdiff 1 (by norm_num)) (hdiff (-1) (by norm_num))
    (hdiff 0 (by norm_num))
  have hB' := (mul_nonneg (cg_pos hδ hη).le (sq_nonneg _)).trans he.subcritical
  have hτ' := (abs_nonneg _).trans he.abs_le
  have ha := anchor_admissible hη hτ' hB'
  have hb := anchor_admissible hξ hτ' hB'
  have ha' : ‖initial η (anchor ℓ)‖ ≤ T :=
    (norm_raw hδ hη hB ha).trans_le (rawNorm_le hδ hη hτ hB ha)
  have hd := hlip η ξ _ _ hη hξ ha hb
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hd
  have hm := hf.mass hδ hξ
  have h₂ : ‖massQ η e • initial η (anchor ℓ) - massQ ξ e • initial ξ (anchor ℓ)‖ ≤
      U * dist η ξ * T + 4 * (L * dist η ξ) := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (massQ ξ e • initial η (anchor ℓ)) _).trans ?_
    rw [← sub_smul, ← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hm.1]
    exact add_le_add (mul_le_mul hmass ha' (norm_nonneg _) (by positivity))
      (mul_le_mul hm.2 hd (norm_nonneg _) (by norm_num))
  rw [hf.initial_eq hδ hη hτ hB he.subcritical, hf.initial_eq hδ hξ hτ hB hlevel,
    add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem normalize_error {x y : Path.Space} {t r : ℝ} (ht : 0 < t)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hx : t ≤ ‖x‖)
    (he : ‖x-y‖ ≤ t/2*r) :
    t/2 ≤ ‖y‖ ∧ ‖Path.profile y - Path.profile x‖ ≤ r := by
  have hy : t/2 ≤ ‖y‖ := by
    linarith [norm_le_norm_sub_add x y, mul_le_of_le_one_right (half_pos ht).le hr']
  have hp (v : Path.Space) (hv : 0 < ‖v‖) : ‖v‖ • Path.profile v = v := by
    rw [Path.profile, smul_smul, mul_inv_cancel₀ hv.ne', one_smul]
  have hx' := ht.trans_le hx
  have hy' := (half_pos ht).trans_le hy
  refine ⟨hy, ?_⟩
  rw [norm_sub_rev]
  apply le_of_mul_le_mul_left _ hx'
  have hdist : ‖‖x‖ • (Path.profile x - Path.profile y)‖ ≤ 2 * ‖x-y‖ := by
    rw [smul_sub, hp x hx']
    have hb : ‖y - ‖x‖ • Path.profile y‖ ≤ ‖x-y‖ := by
      conv_lhs => arg 1; lhs; rw [← hp y hy']
      rw [← sub_smul, norm_smul, Real.norm_eq_abs, Path.profile_unit y hy', mul_one, abs_sub_comm]
      exact abs_norm_sub_norm_le x y
    exact (norm_sub_le_norm_sub_add_norm_sub x y _).trans
      (by rw [two_mul]; exact add_le_add le_rfl hb)
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x)] at hdist
  linarith only [hdist,he,mul_le_mul_of_nonneg_right hx hr]

end GraphClustering.GraphInputs
end
