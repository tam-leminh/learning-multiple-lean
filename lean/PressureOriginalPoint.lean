module

public import PressureOriginalIntegrated
public import PressureOriginalFBound
public import PressureOriginalMuLaw

/-! Uniform pointwise bound for the integrated field of a pair of populations. -/

@[expose] public section
noncomputable section
open Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Reference
namespace GraphClustering.Pressure.Original

variable {n ℓ : ℕ} [NeZero ℓ] {X Y : Population ℓ} {v : Vertex n ℓ} {δ T K b g : ℝ}

/-- The empirical error is uniform in the field. The quadratic penalty around
the stationary point uses only the common population bounds. -/
theorem integrated_point (H : Partners X Y δ T) (he : Emp X v (K/√n))
    (hv : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (hK : 0 ≤ K) (hn : 0 < n)
    (hp : LoadingPair (given X) (given Y) |b| g) (h : ℝ) :
    integrated (given Y) (Empirical.deg v) (root v.2) (X.τ*Y.τ) b (tanh h) ≤
      exp (n*prodS X Y*b^2/2 + fieldCost δ K*√n*(h^2+b^2) -
        coefficientMin δ T/2*n*(|b|-mu (mass X.η) (crossR X.η X.triple Y.triple)
          (coefficient X Y) |h|)^2) := by
  obtain ⟨d,hd,hX⟩ := H.left.box
  have hY := given_same_laws hd hX H.same
  refine (he.integrated_le_F hv hY H.left.pos H.product.1 hK hn h b).trans (exp_le_exp.mpr ?_)
  have hf := F_bound (h := |h|) (b := |b|) (γ := g) hd hX H.left.admissible H.admissible
    (given_laws hd hX) hY (by rwa [abs_abs]) (population_law H) (ρ := X.τ*Y.τ) rfl
    (by rw [X.mean_eq]; rfl) H.sign (population_moments H).subcritical H.positive_J
  rw [sq_abs,abs_abs,abs_abs] at hf
  have hc := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (coefficient_bounds H).1 (by norm_num : (0:ℝ) ≤ 2))
    (sq_nonneg (|b|-mu (mass X.η) (crossR X.η X.triple Y.triple) (coefficient X Y) |h|))
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (hf.trans (sub_le_sub le_rfl hc)) (Nat.cast_nonneg n)) le_rfl).trans_eq ?_
  unfold prodS
  ring

end GraphClustering.Pressure.Original
end
