module

public import PropOneNullSmall
public import Lemma25

/-! Moving the finite sum over sign labels inside the angular density. -/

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


variable {I : Type} [Fintype I]

theorem move_integral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} (F : I → Ω → ℝ≥0∞) :
    ∑ i, ∫⁻ x, F i x ∂μ ≤ ∫⁻ x, ∑ i, F i x ∂μ := by
  simpa only [one_mul] using move_sum μ univ (fun _ => 1) F


private theorem post_sum (P : Population ℓ) (d : Fin n → ℕ)
    (F : I → LocalTest n ℓ) :
    ∑ i, Pressure.postMean P d (F i) ≤
      Pressure.postMean P d (fun x z => ∑ i, F i x z) := by
  unfold Pressure.postMean
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_sum]
  exact mul_le_mul_right (move_integral (fun i => F i x)) _

private theorem joint_sum (P : Population ℓ) (F : I → GraphTest n ℓ) :
    ∑ i, jointMean P P (F i) ≤
      jointMean P P (fun g a x z j t => ∑ i, F i g a x z j t) := by
  unfold jointMean graphMean
  rw [sum_comm]
  refine sum_le_sum fun g _ => ?_
  rw [← mul_sum,sum_comm]
  refine mul_le_mul_right (sum_le_sum fun a _ => ?_) _
  rw [← mul_sum]
  apply mul_le_mul_right
  unfold doubleMean
  refine (post_sum P (degree g) (fun i x z => Pressure.postMean P (degree g)
    (F i g a x z))).trans ?_
  exact sum_le_sum fun x _ => mul_le_mul_right
    (lintegral_mono fun z => post_sum P _ (fun i => F i g a x z)) _

private theorem joint_mono (P : Population ℓ) (F G : GraphTest n ℓ)
    (h : ∀ g a x z j t, F g a x z j t ≤ G g a x z j t) :
    jointMean P P F ≤ jointMean P P G :=
  sum_le_sum fun _ _ => mul_le_mul_right (sum_le_sum fun _ _ => mul_le_mul_right
    (sum_le_sum fun _ _ => mul_le_mul_right (lintegral_mono fun _ =>
      sum_le_sum fun _ _ => mul_le_mul_right (lintegral_mono (h _ _ _ _ _)) _) _) _) _

theorem mass_sum (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ)
    (F : I → Test n p ℓ) (G : Test n p ℓ)
    (h : ∀ g a x j r, ∑ i, F i g a x j r ≤ G g a x j r) (w v : E p) :
    ∑ i, massAt P P U U H (F i) w v ≤ massAt P P U U H G w v := by
  refine (joint_sum P (fun i => integrated P P U U H (F i) w v)).trans
    (joint_mono P _ _ ?_)
  intro g a x z j t
  unfold integrated
  refine (move_integral (μ := stdGaussian (Data n p))
    (fun i Y => integrand P P U U H (F i) g a x j ((w,v),(z,t),Y))).trans
    (lintegral_mono fun Y => ?_)
  unfold integrand
  rw [← mul_sum]
  exact mul_le_mul_right (h g a x j _) _


theorem angle_sum (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ) (hp : 1 < p)
    (F : I → Test n p ℓ) (G : Test n p ℓ) (hF : ∀ i, Valid (F i)) (hG : Valid G)
    (h : ∀ g a x j r, ∑ i, F i g a x j r ≤ G g a x j r) :
    ∑ i, ∫⁻ y, angleDensity P P U U H (F i) y ≤ ∫⁻ y, angleDensity P P U U H G y := by
  simp only [angleDensity,← density_int hp (mmassAt P P hU hU H hG),
    ← density_int hp (mmassAt P P hU hU H (hF _))]
  exact (move_integral (μ := pairLaw p) (fun i z => massAt P P U U H (F i) z.1 z.2)).trans
    (lintegral_mono fun z => mass_sum P U H F G h z.1 z.2)

end GraphClustering.Recovery
end
