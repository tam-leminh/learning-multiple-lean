module

public import LikelihoodOriginalJoint
public import LikelihoodOriginalGain
public import LikelihoodOriginalDecay
public import LikelihoodGuarantee

/-! Original pressure argument for the angular likelihood. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Original

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



variable {A W C : ℝ}

def Control (P Q : Population ℓ) (U : Set (Vertex n ℓ)) (δ K A W : ℝ) :=
  ∀ B : ℝ, PostCap P Q U δ K B (ENNReal.ofReal
    (A * exp (n*prodS P Q*B^2/2 + W*(n*B^2)/√n)))

def cost (δ T K A : ℝ) := ratioCost δ (cap δ T) K (T+1)^2 * A

theorem fixed_angle [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (hF : Valid F) (hc : AtAngle P Q U V H F y c) (hw : scaled w v = y)
    (ha : 0 < A) (hw' : 0 < W) (hcap : Control P Q U δ K A W) :
    massAt P Q U V H F w v ≤ ex (gain P Q δ W b H n y) *
      (c * ENNReal.ofReal (cost δ T K A)) ∧
    (2*√p < ‖v‖ → massAt P Q U V H F w v = 0) := by
  by_cases hz : Three.Radial H w ∧ Three.Radial H v
  · refine ⟨?_,fun h' => False.elim ((hz.2.size s.radial.cols).not_gt h')⟩
    refine (mass_bound s h hU hV hF hc hw (hcap _) (ENNReal.ofReal_pos.mpr
      (mul_pos ha (exp_pos _)))).trans ?_
    have hp : 0 ≤ ratioCost δ (cap δ T) K (T+1) := (exp_pos _).le
    rw [cost,ENNReal.ofReal_mul ha.le,ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow hp,← hw]
    refine le_trans ?_ (mul_le_mul_left (ex_mono (gain_bound s h hz.1 hz.2 hw'.le)) _)
    unfold ex
    exact le_of_eq (by ac_rfl)
  · simp [massAt_zero P Q U V F hz]

theorem density25 [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (ha : 0 < A) (hw' : 0 < W) (hcap : Control P Q U δ K A W)
    (h₁ : 4*exp 3 * cost δ T K A ≤ C) (h₂ : 3*(b*H)+8*W ≤ C)
    (hF : Valid F) (hc : AtAngle P Q U V H F y c) :
    angleDensity P Q U V H F y ≤
      c * envelope (level P) (gap P Q) C (δ/4) n p y := by
  by_cases hy : y ∈ band p
  · have hg := decay_near P Q n p y h₂ (le_refl (δ/4))
    have hu : 4 * ex 3 * ENNReal.ofReal (cost δ T K A) ≤
        ENNReal.ofReal C := by
      rw [ex,← ENNReal.ofReal_ofNat (n := 4),← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h₁
    refine (density_bound s.radial.three hy (fun _ _ hw => fixed_angle s h hU hV hF hc hw ha hw' hcap)).trans ?_
    rw [← mul_assoc,mul_assoc 4,← ex_mul]
    refine (mul_le_mul_left (mul_le_mul_right (ex_mono hg) _) _).trans ?_
    rw [ex_mul,envelope]
    refine le_trans ?_ (mul_le_mul_right (mul_le_mul' hu le_self_add) c)
    exact le_of_eq (by ac_rfl)
  · simp [angleDensity,density,hy]

theorem pair_bounds [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (ha : 0 < A) (hw' : 0 < W) (hcap : Control P Q U δ K A W)
    (h₁ : 4*exp 3 * cost δ T K A ≤ C) (h₂ : 3*(b*H)+8*W ≤ C) :
    PairBounds P Q U V H C (δ/4) p := by
  refine ⟨fun _ hF => mangleDensity P Q hU.measurable hV.measurable H hF,
    fun _ hF => angle_density P Q hU.measurable hV.measurable H hF (by have := s.radial.three; omega),
    fun _ _ => density_support _,?_,fun _ hF _ _ hc => density25 s h hU hV ha hw' hcap h₁ h₂ hF hc⟩
  intro y
  simpa only [one_mul] using density25 s h hU hV ha hw' hcap h₁ h₂ unit_valid (unit_angle P Q U V H y)

end GraphClustering.Likelihood.Original
end
