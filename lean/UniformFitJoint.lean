module

public import NetFitJoint
public import UniformGridProgram

/-! Lemma 18 for the explicit estimator. The truth stays in the original
box, and all candidates share the same rounded degree fit and the same
posterior draws on the observed graph. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.UniformFit

open MeasureTheory Real Degree LocalLaw PairTest GraphClustering.Path GraphClustering.Path.Basis

variable {ℓ : ℕ} [NeZero ℓ] {δ R : ℝ}

open NetEval

theorem fit_certificate (ℓ : ℕ) [NeZero ℓ] (δ R : ℝ) {n : ℕ} (hn : 0 < n) :
    ∃ w r : Fin ℓ → Expr (NetFit.Input ℓ),
      (∀ i, NetFit.basic (w i) ∧ NetFit.basic (r i)) ∧
      (∑ i, ((w i).ops + (r i).ops)) ≤
        NetFit.fitWork ℓ (NetFit.scale δ R) 1 * 2 ^ (2*(2*ℓ-1)+3) * n ^ (2*(2*ℓ-1)+3) ∧
      ∀ z : Fin (2*ℓ) → ℝ, let ρ := NetFit.fitInput δ R z
        (∀ i, (w i).safe ρ ∧ (r i).safe ρ) ∧
        fit δ R n z = (fun i => (w i).eval ρ, fun i => (r i).eval ρ) := by
  let P := UniformGrid.program ℓ (NetFit.scale δ R) (mesh n) (NetFit.scale_pos δ R) (mesh_pos _)
  have h := UniformGrid.dyadic_fit (ℓ := ℓ) δ R hn
  exact ⟨P.weight,P.rate,(h 0).1,(h 0).2.2.2,fun z => ⟨(h z).2.1,(h z).2.2.1.symm⟩⟩

/-- All conclusions of (38) together with the error in (31). The law
uses exactly the histogram estimator from `fit_certificate`. -/
theorem fit_joint (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ A : ℕ, 0 < A ∧ FitGrid {ξ : Param ℓ | InBox (δ/2) (R+1) ξ} A (fit δ R) ∧
    ∀ B₀ B₁ B₂ ρ G d Λ m : ℝ, 0 ≤ B₀ → B₀ < B₁ → B₁ < B₂ → B₂ < 1 →
      0 < ρ → 0 < G → 0 < d → 0 < m →
    ∃ C D c : ℝ, 0 < C ∧ 0 < D ∧ 0 < c ∧
    ∀ᶠ n : ℕ in atTop, ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ →
      P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
      let θ := fun g : Graph n => fit δ R n (histogram ℓ g)
      IsProbabilityMeasure (walkLaw P θ) ∧
      MeasurableSet (walkJointSuccess P θ B₁ B₂ G d D c C) ∧
      1 - (2*C + A * √95) * (n : ℝ)^(-m) ≤
        (walkLaw P θ).real (walkJointSuccess P θ B₁ B₂ G d D c C) := by
  obtain ⟨A,hA,hgrid,hfit⟩ := fit_estimation hδ hR hbox
  refine ⟨A,hA,hgrid,?_⟩
  intro B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm
  have hδ' : 0 < δ/2 := by positivity
  have hR' : δ/2 ≤ R+1 := by linarith
  have hmom := Walk.walk_moments ℓ hδ' (R+1) G (h₀.trans_lt (h₁.trans h₂)) hB hρ
  obtain ⟨C,D,c,hC,hD,hc,hmain⟩ := NetFit.joint_of_fit (truth := InBox δ R) hδ' hR'
    (fun _ hη => NetFit.enlarge hδ hη) hgrid hfit B₀ B₁ B₂ ρ G d Λ m h₀ h₁ h₂ hB hρ hG hd hm hmom
  refine ⟨C,D,c,hC,hD,hc,?_⟩
  filter_upwards [hmain] with n hn
  intro P hη hτ hP hΛ θ
  obtain ⟨hp,hm',hb⟩ := hn P hη hτ hP hΛ
  refine ⟨hp,hm',le_trans ?_ hb⟩
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (add_le_add_left (by linarith : C ≤ 2*C) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) _

end GraphClustering.UniformFit
end
