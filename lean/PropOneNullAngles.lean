module

public import PropOneNullQuad

/-! The sign-pair density decays uniformly at all angles. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


variable {u ρ α C c l r : ℝ}

theorem angular_gain (hp : Side n p b) (hα : 0 < α) (hρ : 16 * b * α ≤ ρ)
    (hl : l ≤ 1 + α) (hC : C / √n ≤ α) (hy : ρ*n ≤ y^2) (c : ℝ) :
    Angular.exponent l 0 C c n p y ≤ -(α*ρ)*n := by
  have hq : 16 * α * p ≤ y^2 := by
    linarith only [mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left hp.reverse hα.le,hy]
  have hp' := hp.hp
  have hw : 4 * α * y^2 ≤ y^4 / (4 * p) := by
    rw [le_div_iff₀ (by positivity : (0:ℝ) < 4 * p)]
    linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg y)]
  unfold Angular.exponent
  linarith only [hw,mul_le_mul_of_nonneg_right hl (sq_nonneg y),
    mul_le_mul_of_nonneg_right hC (sq_nonneg y),mul_le_mul_of_nonneg_left hy hα.le,
    mul_nonneg hα.le (sq_nonneg y)]

theorem large_density (hp : Side n p b) (hα : 0 < α) (hρ : 16 * b * α ≤ ρ)
    (hl : level P ≤ 1 + α) (hC : C / √n ≤ α) (hc : 0 < C)
    (hy : ρ*n ≤ y^2) (hr : r ≤ min c (α*ρ))
    (hd : Comparison P P U U H C c p) (ε : ℝ) :
    angleDensity P P U U H (bad (p := p) ε) y ≤
      ENNReal.ofReal (2*C*exp (-r*n)) := by
  have hb : AtAngle P P U U H (bad (p := p) ε) y 1 := by
    intro g _ a x j w v z t _ _ _
    by_cases h : ε < overlap (marks x) (marks j) <;> simp [conditional,bad,h]
  refine (hd.further _ (bad_valid ε) _ _ hb).trans ?_
  rw [one_mul,envelope,gap_self]
  obtain ⟨hr₁,hr₂⟩ := le_min_iff.mp hr
  have h₁ := (angular_gain hp hα hρ hl hC hy c).trans
    (mul_le_mul_of_nonneg_right (neg_le_neg hr₂) (Nat.cast_nonneg (α := ℝ) n))
  have h₂ := mul_le_mul_of_nonneg_right (neg_le_neg hr₁) (Nat.cast_nonneg (α := ℝ) n)
  refine (mul_le_mul_right (add_le_add (ex_mono h₁) (ex_mono h₂)) _).trans_eq ?_
  rw [ex,← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le,← ENNReal.ofReal_mul hc.le]
  congr 1
  ring

theorem small_density [NeZero ℓ] (s : Size δ T K b H n p) (h : Range P δ T)
    (hU : Restricted h K U) (hu : 0 < u) (he : 0 < ε)
    (hu' : quadCost δ T * u ≤ ε / 4) (hy : y^2 ≤ (u*ε/16)^2*n)
    (hr : r ≤ u*ε/4) (hC : 4*exp 3 * uniformCost δ T K ≤ C) :
    angleDensity P P U U H (bad (p := p) ε) y ≤
      ENNReal.ofReal (2*C*exp (-r*n)) := by
  by_cases hband : y ∈ band p
  · have hk := uniformCost_pos h.pos (zero_lt_one.trans_le h.big) K
    have ht : decay p y ≤ 3 := by
      rw [decay]
      exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))
    have hb := mul_le_mul_of_nonneg_right (neg_le_neg hr) (Nat.cast_nonneg (α := ℝ) n)
    refine (density_bound (F := massAt P P U U H (bad ε)) s.radial.three hband
      (c := ENNReal.ofReal (2 * uniformCost δ T K * exp (-(u*ε/4)*n))) ?_).trans ?_
    · intro w v hw
      by_cases hz : Three.Radial H w ∧ Three.Radial H v
      · refine ⟨small_mass s h hU s.radial.hn hu hu' ?_,
          fun h' => False.elim ((hz.2.size s.radial.cols).not_gt h')⟩
        exact beta_small h s.radial.hn (hz.1.two s.radial.hp s.radial.cols)
          (hz.2.two s.radial.hp s.radial.cols) hu he (hw ▸ hy)
      · simp [massAt_zero P P U U (bad ε) hz]
    · rw [ex,← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc
        _ = 2 * (4 * exp (decay p y) * uniformCost δ T K) * exp (-(u*ε/4)*n) := by ring
        _ ≤ 2 * (4 * exp 3 * uniformCost δ T K) * exp (-r*n) := by gcongr
        _ ≤ 2*C*exp (-r*n) := by gcongr
  · simp [angleDensity,density,hband]

end GraphClustering.Recovery
end
