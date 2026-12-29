module

public import UniformColorsSetup
public import GraphSweepCost

/-! The two size registers shared by the estimators. The walk cutoff is
selected by comparisons at run time. A second stage can then be generated
using just the returned integer and the repetition count. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformLayout
open Filter UniformColors Path.Basis GraphSweepCost

structure Ready (n K : ℕ) (B : ℝ) : Prop where
  stop : Cutoff.run n B = walkCutoff n B
  cutoff : (Cutoff.program n).eval (fun _ => B) = (walkCutoff n B : ℝ)
  repeatCount : (repetitions n K).eval (fun _ => B) = ((n^K : ℕ):ℝ)
  safe : (Cutoff.program n).safe (fun _ => B)
  safeCount : (repetitions n K).safe (fun _ => B)

theorem eventually_ready {B : ℝ} (K : ℕ) (h₀ : 0 < B) (h₁ : B < 1) :
    ∃ a : ℕ, ∀ᶠ n : ℕ in atTop, Ready n K B ∧
      walkCutoff n B + 1 ≤ n ∧ 2^(walkCutoff n B + 1) ≤ n^a := by
  obtain ⟨a,ha⟩ := Path.Color.table_length_power h₀ h₁
  refine ⟨a,?_⟩
  filter_upwards [ha,setup K B] with n h hs
  obtain ⟨hr,he,hrep,hc,hsafe,_⟩ := hs
  exact ⟨⟨hr,he,hrep,hc,hsafe⟩,h _ (walkCutoff_spec n h₀ h₁).2.2⟩

theorem polynomial (K : ℕ) : Poly (fun n _ => setupWork n K) :=
  ⟨17+2*K,2,fun n _ => (setup_bound n K).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))⟩

end GraphClustering.UniformLayout
