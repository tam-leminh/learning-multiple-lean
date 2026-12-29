module

public import TrialGraphMatrix

/-! Simultaneous screening and probe inputs on a single joint event. -/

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

variable {B u : ℝ}

structure Ready (F : Classes ℓ) (B₁ B₂ Λ : ℝ) (P : Population ℓ) (l B K : ℝ)
    (d : Base ℓ n p k B₂) : Prop where
  fit : dist (CandidateNet.fit F d.1.2.1.2.1) P.η ≤ K * noise n
  box : InBox (F.δ/2) (F.R+1) (CandidateNet.fit F d.1.2.1.2.1)
  existsNear : let ξ := CandidateNet.fit F d.1.2.1.2.1
               ∃ i : Index ℓ n, keep F B₁ ξ i ∧ gap P.η P.triple ξ (candidate ξ i) ≤ Path.scale n
  screen : let ξ := CandidateNet.fit F d.1.2.1.2.1
           ∀ i : Index ℓ n, keep F B₁ ξ i →
             let A := GraphApprox.rawMatrix F B₂ (Path.Color.bitDraws d.2)
               d.1.2.1.2.1 d.1.2.1.2.2 (candidate ξ i)
             1/2 ≤ Path.Z A ∧ (Path.normalized A ^ 4).trace ≤ K * n
  inputs : let ξ := CandidateNet.fit F d.1.2.1.2.1
           ∀ i : Index ℓ n, keep F B₁ ξ i →
             ∀ r : ℝ, 0 < r → r ≤ 1/4 → K * Path.scale n ≤ r →
             ∀ σ : ℝ, 1/(2*Λ) ≤ σ → σ ≤ 1 → σ*l ≤ 1 + 1.01*r →
             let H := Replicate.operator (GraphApprox.matrix F B₂ (Path.Color.bitDraws d.2)
               d.1.2.1.2.1 d.1.2.1.2.2 (candidate ξ i))
             Probe.Inputs (spike P d σ) H B 0 r ∧
             |(spike P d σ).rate H - √(σ*l) * (1 - gap P.η P.triple ξ (candidate ξ i) ^ 2 / 2)| ≤
               r / 40

def Common (F : Classes ℓ) (B₁ B₂ D c C b : ℝ) (P : Population ℓ)
    (d : Base ℓ n p k B₂) : Prop :=
  d.1.1 ∈ GraphRetain.radius p n b ∧
  d.1.2 ∈ Good F B₁ B₂ D c C P ∩ GraphRetain.bounded n ℓ ∧
  GraphApprox.Accurate F B₂ d.1.2 (Path.Color.bitDraws d.2)

omit [NeZero ℓ] in
private theorem radial {w : Probe.E p} (hb : 1 ≤ b) (hs : Probe.Side n p b)
    (hw : w ∈ GraphRetain.radius p n b) : |‖Three.U w‖^2-1| ≤ Path.scale n := by
  rw [Three.U, Probe.scaled_sq]
  have h := GraphRetain.radius_norm hb hs hw
  rw [Replicate.inner_dot, real_inner_self_eq_norm_sq] at h
  exact h

private theorem scale_small (a : ℝ) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, a * Path.scale n ≤ u := by
  have h := Path.scale_tendsto_zero.const_mul a
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hu)

theorem ready_of_common (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) (C D c W : ℝ) :
    ∃ B K : ℝ, 2 ≤ B ∧ 1 ≤ K ∧ W ≤ K ∧
    ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
    ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → 1 ≤ l →
    ∀ (k : ℕ) (d : Base ℓ n p k B₂), Common F B₁ B₂ D c C b P d → Ready F B₁ B₂ Λ P l B K d := by
  obtain ⟨u,hu,hmin⟩ := affinity_eventually S
  let M := Path.momentCap D (lower F)
  let E := Path.signalFactor D (lower F) * c
  let B := max (max b 4) (max (8*(Λ*span F B₁)) (M+5))
  let K := max (max 1 W) (max C (max (M+1) (40*(2*E+4))))
  have hb₁ : b ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hb₂ : 4 ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have hb₃ : 8*(Λ*span F B₁) ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hb₄ : M+5 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hk₁ : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hk₂ : W ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have hk₃ : C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hk₄ : M+1 ≤ K := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hk₅ : 40*(2*E+4) ≤ K := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have hΛ' := zero_lt_one.trans_le hΛ
  refine ⟨B,K,by linarith only [hb₂],hk₁,hk₂,?_⟩
  filter_upwards [linked_eventually S hB hB' C C, hmin C, grid_near S C,
    Path.Approx.small_eventually (by norm_num : (0:ℝ) < 1/10) 2,
    scale_small c (by norm_num : (0:ℝ) < 1/10),
    Path.scale_tendsto_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    scale_small (2*E+4) (by positivity : 0 < 1/(2*Λ)*u)]
    with n hlink hmin' hnear hsmall hscale hs hu'
  rintro p hp P l hP hl k d ⟨hw,⟨hv,hx⟩,ha⟩
  let ξ := CandidateNet.fit F d.1.2.1.2.1
  have hξ := fit_box F hp.hn d.1.2.1.2.1
  have hd : dist ξ P.η ≤ C * noise n := (paramDistance_bounds _ _).1.trans hv.2
  have hh := hlink P l hP ξ hξ hd _ _ _ hv
  refine ⟨hd.trans (mul_le_mul_of_nonneg_right hk₃ (sqrt_nonneg _)), hξ,
    hnear P l hP ξ hξ hd,?_,?_⟩
  · intro _ i hi
    have hc := control_matrix S hP hsmall hscale hh hv hx ha hi.valid
    exact ⟨hc.1,hc.2.screen.trans (mul_le_mul_of_nonneg_right hk₄ (Nat.cast_nonneg _))⟩
  · intro _ i hi r hr hr' hk σ hσ hσ' hlevel
    have hc := (control_matrix S hP hsmall hscale hh hv hx ha hi.valid).2
    have hu₀ := hmin' P l hP ξ hξ hd _ hi.valid
    have he : (2*E+4)*Path.scale n ≤ r/40 := by
      have hg := (mul_le_mul_of_nonneg_right hk₅ (Replicate.scale_pos hp.hn).le).trans hk
      linarith only [hg]
    have hi' := hc.inputs S hP hl hΛ hp hb₁ hb₂ hb₃ hb₄ (radial hb hp hw) hs
      (affinity_abs S hP hξ hi.valid)
      (hu'.trans (mul_le_mul_of_nonneg_left hu₀ (by positivity))) (hu.le.trans hu₀)
      hr hr' he hσ hσ' hlevel
    rw [gap_affinity S hP hξ hi.valid] at hi'
    exact hi'

end GraphClustering.TrialSearch
end
