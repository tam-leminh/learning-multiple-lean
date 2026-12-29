module

public import RowStatsConditional

/-! Integrate the common Gaussian direction without assuming independent feature rows marginally. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {x : Fin n → Label ℓ} {z d : Fin n → ℝ} {w : Probe.E p}


def price (P : Population ℓ) (n p : ℕ) :=
  2 * p + 8 * gain P n p + 12 * (gain P n p)^2 * n

theorem coeff_pos (P : Population ℓ) (hs : Probe.Side n p b) : 0 < coeff P n p := by
  have hn := hs.hn
  have hp := hs.hp
  exact div_pos P.strength (by positivity)

theorem price_pos (P : Population ℓ) (hs : Probe.Side n p b) : 0 < price P n p := by
  have hp := hs.hp
  have hc := coeff_pos P hs
  unfold price gain
  positivity

theorem combined_cost (P : Population ℓ) (hs : Probe.Side n p b) (d : Fin n → ℝ)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) :
    2*p*normSum d + 4*coeff P n p*mix (fun i => d i^2) z*p +
      (coeff P n p*mix d z)^2 * (p*2+(p:ℝ)^2) ≤ price P n p * normSum d := by
  have hc := coeff_pos P hs
  have hp : 1 ≤ (p:ℝ) := by exact_mod_cast hs.hp
  have hh : (p:ℝ)*2 + p^2 ≤ 3*p^2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mix_weight d hz) (by positivity : 0 ≤ 4*coeff P n p))
    (Nat.cast_nonneg (α := ℝ) p)
  have h2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mix_sq d hz) (sq_nonneg (coeff P n p)))
    (by positivity : 0 ≤ 3*(p:ℝ)^2)
  rw [mul_pow]
  refine (add_le_add (add_le_add_right h1 _)
    ((mul_le_mul_of_nonneg_left hh (by positivity)).trans h2)).trans_eq ?_
  unfold price gain
  ring

theorem direction_bound (P : Population ℓ) (hs : Probe.Side n p b)
    (x : Fin n → Label ℓ) (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) (d : Fin n → ℝ) :
    Bound ((stdGaussian (Probe.E p)).prod (stdGaussian (Angular.Data n p)))
      (fun y => weighted d (y.2 + Likelihood.signal P y.1 x z))
      (gain P n p * mix d z) (price P n p * normSum d) := by
  let H := stdGaussian (Probe.E p)
  let A := coeff P n p * mix d z
  let B := 4 * coeff P n p * mix (fun i => d i^2) z
  let f := fun w : Probe.E p => 2 * p * normSum d + B * lengthSq w + A^2 * (lengthSq w)^2
  have he := (length_bound p).lp
  have h1 := (he.integrable (by norm_num)).const_mul B
  have h2 := he.integrable_sq.const_mul (A^2)
  have h3 : Integrable (fun w => 2*p*normSum d + B*lengthSq w) (stdGaussian (Probe.E p)) :=
    (integrable_const (μ := H) (2*p*normSum d)).add h1
  have hb : Integrable f H := h3.add h2
  have hm : Measurable (fun y : Probe.E p × Angular.Data n p =>
      weighted d (y.2 + Likelihood.signal P y.1 x z)) :=
    (measurable_excess _).comp
      (measurable_snd.add (Likelihood.msignal P x measurable_fst measurable_const))
  have h := pool (A := fun w => A * lengthSq w) hm hb
    (Eventually.of_forall fun w => fixed_mean P hs w x hz d)
  rw [integral_const_mul, (length_bound p).avg] at h
  rw [show gain P n p * mix d z = A*p by unfold gain A; ring]
  apply h.weaken
  unfold f H
  rw [integral_add h3 h2, integral_add (integrable_const _) h1,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_const_mul,(length_bound p).avg]
  exact (add_le_add_right (mul_le_mul_of_nonneg_left (length_bound p).moment
    (sq_nonneg A)) _).trans (combined_cost P hs d hz)

end GraphClustering.RowStats
end
