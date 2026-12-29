module

public import PressureOriginalMuBase

/-! Existence, uniqueness and strict upper estimate for the stationary point. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {a b h x y D R : ℝ}


namespace Law

variable (H : Law w c a)
include H

theorem summand_nonneg (hh : 0 ≤ h) (hb : 0 ≤ b) (k : ℕ) :
    0 ≤ w k*(response c h k/(1+b*response c h k)) :=
  mul_nonneg (H.nonneg k) (div_nonneg (H.response_nonneg hh k) (H.denom_pos hh hb k).le)

theorem summand_le (hh : 0 ≤ h) (hb : 0 ≤ b) (k : ℕ) :
    w k*(response c h k/(1+b*response c h k)) ≤ w k*2 :=
  mul_le_mul_of_nonneg_left
    ((div_le_self (H.response_nonneg hh k) (le_add_of_nonneg_right
      (mul_nonneg hb (H.response_nonneg hh k)))).trans (H.response_le k h)) (H.nonneg k)

theorem score_sum (hh : 0 ≤ h) (hb : 0 ≤ b) :
    HasSum (fun k => w k*(response c h k/(1+b*response c h k))) (score w c h b) :=
  (Summable.of_nonneg_of_le (H.summand_nonneg hh hb) (H.summand_le hh hb)
    (H.mass.summable.mul_right 2)).hasSum

theorem score_nonneg (hh : 0 ≤ h) (hb : 0 ≤ b) : 0 ≤ score w c h b :=
  tsum_nonneg (H.summand_nonneg hh hb)

theorem score_le (hh : 0 ≤ h) (hb : 0 ≤ b) : score w c h b ≤ 2 := by
  simpa only [one_mul] using hasSum_le (H.summand_le hh hb)
    (H.score_sum hh hb) (H.mass.mul_right 2)

theorem score_continuous (hh : 0 ≤ h) : ContinuousOn (score w c h) (Set.Ici 0) := by
  unfold score
  refine continuousOn_tsum ?_ (H.mass.summable.mul_right 2) ?_
  · intro k
    refine continuousOn_const.mul (continuousOn_const.div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const)) ?_)
    exact fun x hx => (H.denom_pos hh hx k).ne'
  · intro k b hb
    rw [Real.norm_eq_abs,abs_of_nonneg (H.summand_nonneg hh hb k)]
    exact H.summand_le hh hb k

theorem root_exists (hh : 0 ≤ h) : ∃ u, 0 ≤ u ∧ a*u = score w c h u := by
  have ha := H.coeff
  let F := fun u => a*u - score w c h u
  have hc : ContinuousOn F (Set.Icc 0 (2/a)) :=
    ((continuousOn_const.mul continuousOn_id).sub (H.score_continuous hh)).mono
      (fun _ hx => hx.1)
  have he : 0 ∈ Set.Icc (F 0) (F (2/a)) := by
    unfold F
    rw [mul_zero,mul_div_cancel₀ _ ha.ne']
    exact ⟨sub_nonpos.mpr (H.score_nonneg hh le_rfl),sub_nonneg.mpr (H.score_le hh (by positivity))⟩
  obtain ⟨u,hu,hf⟩ := intermediate_value_Icc (by positivity) hc he
  exact ⟨u,hu.1,sub_eq_zero.mp hf⟩

theorem mu_spec (hh : 0 ≤ h) : 0 ≤ mu w c a h ∧ a*mu w c a h = score w c h (mu w c a h) := by
  rw [mu,dite_eq_left (H.root_exists hh)]
  exact (H.root_exists hh).choose_spec

theorem mu_nonneg (hh : 0 ≤ h) : 0 ≤ mu w c a h := (H.mu_spec hh).1

theorem mu_le (hh : 0 ≤ h) : mu w c a h ≤ 2/a := by
  rw [le_div_iff₀' H.coeff,(H.mu_spec hh).2]
  exact H.score_le hh (H.mu_nonneg hh)

theorem score_anti (hh : 0 ≤ h) (hx : 0 ≤ x) (hxy : x ≤ y) :
    score w c h y ≤ score w c h x := by
  refine hasSum_le ?_ (H.score_sum hh (hx.trans hxy)) (H.score_sum hh hx)
  intro k
  have hr := H.response_nonneg hh k
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hr (H.denom_pos hh hx k) ?_)
    (H.nonneg k)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hxy hr)

theorem root_order (hh : 0 ≤ h) (_hx : 0 ≤ x) (hy : 0 ≤ y)
    (he : a*x ≤ score w c h x) (hf : score w c h y ≤ a*y) : x ≤ y := by
  by_contra! hlt
  have hle := (he.trans (H.score_anti hh hy hlt.le)).trans hf
  exact (not_lt.mpr hle) (mul_lt_mul_of_pos_left hlt H.coeff)

theorem root_unique (hh : 0 ≤ h) (hb : 0 ≤ b) (he : a*b = score w c h b) :
    b = mu w c a h := by
  obtain ⟨hp,hq⟩ := H.mu_spec hh
  exact le_antisymm (H.root_order hh hb hp he.le hq.ge) (H.root_order hh hp hb hq.le he.ge)

theorem mu_zero : mu w c a 0 = 0 :=
  (H.root_unique le_rfl le_rfl (by simp [score,response])).symm

theorem stationary (hh : 0 ≤ h) :
    HasSum (fun k => w k * (c k * tanh (k*h) / (1 + mu w c a h * c k * tanh (k*h))))
      (a * mu w c a h) := by
  rw [(H.mu_spec hh).2]
  simpa only [response,mul_assoc] using H.score_sum hh (H.mu_nonneg hh)

theorem mu_pos (hh : 0 < h) : 0 < mu w c a h := by
  have hn := H.mu_nonneg hh.le
  have hl := le_hasSum (H.score_sum hh.le hn) 1 (fun k _ => H.summand_nonneg hh.le hn k)
  have ht : 0 < response c h 1 := by simpa [response] using mul_pos H.one (tanh_pos hh)
  have hp := (mul_pos H.pos (div_pos ht (H.denom_pos hh.le hn _))).trans_le hl
  rw [← (H.mu_spec hh.le).2] at hp
  exact pos_of_mul_pos_right hp H.coeff.le

theorem strict_upper (hh : 0 < h) (hJ : HasSum (fun k => w k*k*c k) D) :
    a * mu w c a h < D * tanh h := by
  refine hasSum_lt (i := 1) ?_ ?_ (H.stationary hh.le) (hJ.mul_right (tanh h))
  · intro k
    have hk := H.response_nonneg hh.le k
    have h1 : 1 ≤ 1 + mu w c a h*c k*tanh (k*h) := by
      rw [mul_assoc]
      exact le_add_of_nonneg_right (mul_nonneg (H.mu_nonneg hh.le) hk)
    refine (mul_le_mul_of_nonneg_left (div_le_self hk h1) (H.nonneg k)).trans ?_
    unfold response
    have hm := mul_le_mul_of_nonneg_left (tanh_mul_le k hh.le)
      (mul_nonneg (H.nonneg k) (H.signal k))
    linarith only [hm]
  · simp only [Nat.cast_one,one_mul,mul_one]
    have ht := tanh_pos hh
    have hc := H.one
    have hm := H.mu_pos hh
    rw [mul_assoc (w 1) (c 1)]
    exact mul_lt_mul_of_pos_left (div_lt_self (by positivity)
      (lt_add_of_pos_right _ (by positivity))) H.pos

theorem strict_scaled {ρ B J : ℝ} (hh : 0 < h) (hρ : 0 < ρ) (hB : B < 1)
    (hD : 0 < D) (hJ : 0 < J) (hs : HasSum (fun k => w k*k*c k) (D*J))
    (ha : a = D*ρ*J^2/(1-B)) :
    J*mu w c a h < (1-B)*tanh h/ρ := by
  have he := H.strict_upper hh hs
  have hp : 0 < 1-B := sub_pos.mpr hB
  rw [ha] at he ⊢
  field_simp at he ⊢
  exact he

end Law

end GraphClustering.Pressure.Original
end
