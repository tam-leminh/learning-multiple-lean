module

public import CubeDecoder
public import CubeFamily
public import CubeVolume

/-! The inverse estimate for the coordinate map of a neighbourhood. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube


variable {ℓ : ℕ} [NeZero ℓ] {i j : Fin ℓ} {g : Given}
variable (P : Population ℓ)

def distance (x y : Point i j g) : ℝ :=
  Real.sqrt (∑' a, (profile P.η (triple P x) a - profile P.η (triple P y) a)^2)

theorem profile_inverse (hij : i < j) {l u : ℝ} (hl : 0 < l)
    (ht₁ : l < |P.τ|) (ht₂ : |P.τ| < u) (hu : u < 1) (hb : P.B < 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ S ∈ 𝓝 (0 : Point i j g), ∀ x ∈ S, ∀ y ∈ S,
      dist x y ≤ K * distance P x y := by
  have ht := abs_pos.mp (hl.trans ht₁)
  obtain ⟨D,hD,U,hU,hdec⟩ := triple_inverse (g := g) P hij ht hb
  obtain ⟨δ,R,hδ,hη,_⟩ := P.common_box P
  have hR := (hη.rate i).trans (hη.rate_le i)
  let B := (P.B + 1)/2
  have hB : B < 1 := by unfold B; linarith
  obtain ⟨C,hC,hc⟩ := (profile_geometry (ℓ := ℓ) hδ hR hl
    (ht₁.trans ht₂).le hu hB).1
  have hti := (smooth_interaction (x := (0 : Point i j g)) P).continuousAt
  have h₀ : ∀ᶠ x : Point i j g in 𝓝 0, l < |interaction P x| :=
    hti.abs.eventually (lt_mem_nhds (by simpa only [interaction_zero] using ht₁))
  have h₁ : ∀ᶠ x : Point i j g in 𝓝 0, |interaction P x| < u :=
    hti.abs.eventually (gt_mem_nhds (by simpa only [interaction_zero] using ht₂))
  have h₂ : ∀ᶠ x : Point i j g in 𝓝 0, cg P.η * interaction P x ^ 2 < B := by
    have h : ContinuousAt (fun x => cg P.η * interaction P x ^ 2) (0 : Point i j g) :=
      continuousAt_const.mul (hti.pow 2)
    refine h.eventually (gt_mem_nhds ?_)
    simp only [interaction_zero]
    rw [show cg P.η * P.τ ^ 2 = P.B from P.graph_level]
    unfold B
    linarith
  let S := {x : Point i j g | x ∈ U ∧ l ≤ |(triple P x).2.2| ∧ Admissible P.η u B (triple P x)}
  have hS : S ∈ 𝓝 0 := by
    change ∀ᶠ x in 𝓝 0, x ∈ S
    filter_upwards [hU,h₀,h₁,h₂,valid_nhds (g := g) P hij ht hb] with x hx h₀ h₁ h₂ hv
    refine ⟨hx,h₀.le,?_⟩
    have hm := (law P x hv).moments
    rw [law_triple] at hm
    exact hm.admissible hδ hη h₁.le h₂.le
  refine ⟨max 1 (D*C), le_max_left _ _, S,hS,?_⟩
  intro x hx y hy
  have hh := (hc _ _ _ _ hη hη hx.2.2 hy.2.2 hx.2.1 hy.2.1).2
  rw [Prod.dist_eq, profileDistance, dist_self, max_eq_right dist_nonneg,
    max_eq_right (Real.sqrt_nonneg _)] at hh
  refine (hdec _ hx.1 _ hy.1).trans ?_
  refine (mul_le_mul_of_nonneg_left hh hD.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end GraphClustering.Cube
end
