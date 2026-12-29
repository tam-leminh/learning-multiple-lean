module

public import LikelihoodPaperUniform
public import PressureOriginalPoint

/-! The angular likelihood with separate central and distant fields. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Paper

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



open GraphClustering.Likelihood.Original
variable {A C D q r J ε : ℝ}


open GraphClustering.Pressure.Original GraphClustering.PairCount

/-- The two terms still have to be multiplied by the angular density. -/
def Fields (δ T b r : ℝ) :=
  ∀ {K J : ℝ}, 0 < K → 0 ≤ J →
    ∃ A W : ℝ, 0 < A ∧ 0 ≤ W ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {p ℓ : ℕ} [NeZero ℓ] {P Q : Population ℓ} {U : Set (Vertex n ℓ)}
        {H : ℝ} {w v : E p}, Size δ T K b H n p → ∀ h : Partners P Q δ T,
      Restricted h.left K U →
      (∀ u ∈ U, Emp P u (J/√n) ∧ ∀ i, u.2 i ∈ Set.Icc (0:ℝ) 2) →
      Three.Radial H w → Three.Radial H v →
      PostCap P Q U δ K (beta P Q n w v)
        (ENNReal.ofReal (exp (Original.gain P Q δ W b H n (scaled w v)) *
          (A + exp (p*(scaled w v/√p)^4/8-r*n))))

theorem angular (hd : 0 < δ) (hb : 1 ≤ b) (hr : 0 < r) (hf : Fields δ T b r) :
    AngularEstimate δ T b (min (δ/4) (r/2)) r := by
  intro K H J hk hh hj
  obtain ⟨A,W,hA,hw,hu⟩ := hf hk hj
  let C := 3*(b*H)+8*W
  refine ⟨A,C,hA,?_⟩
  filter_upwards [hu,decay_both hd hw hb hh hr] with n hn hboth
  intro p ℓ _ P Q U hs s h hl hU hE y hy
  let X := (p:ℝ)*(y/√p)^4/8-r*n
  let G := Original.gain P Q δ W b H n y
  refine ⟨ENNReal.ofReal (exp G * (A + exp X)),ENNReal.ofReal_pos.mpr (by positivity),?_,?_⟩
  · intro w v hw₁ hv he
    subst y
    exact hn s h hU hE hw₁ hv
  · obtain ⟨h₁,h₂⟩ := hboth hs h hl hy (le_refl C) (min_le_left _ _) (min_le_right _ _)
    unfold ex
    rw [← ENNReal.ofReal_mul (exp_pos _).le,← mul_assoc,← exp_add,mul_add,
      mul_comm _ A,← exp_add]
    exact ENNReal.ofReal_le_ofReal (add_le_add
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr h₁) hA.le) (exp_le_exp.mpr h₂))

end GraphClustering.Likelihood.Paper
end
