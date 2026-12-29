module

public import ReferenceTangent

/-! Choosing one size threshold before the laws and dimensions. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}
open MeasureTheory
variable {A S ρ M b : ℝ} {j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {T l₀ : ℝ} {e e' : Triple ℓ}


structure Large (δ T K : ℝ) (n : ℕ) : Prop where
  positive : 0 < K
  vertices : 12*cap δ T ≤ n
  length : K*√n ≤ δ*n
  excess : 27*K*√n ≤ surplus δ T*n
  empirical : heightMax δ T*(9*K)*√n ≤ lossMin δ T/2*n

theorem eventually_root (hd : 0 < δ) (K : ℝ) :
    ∀ᶠ n : ℕ in atTop, K*√n ≤ δ*n := by
  have ht : Tendsto (fun n : ℕ => √n) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (K/δ))] with n hn
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀' hd).mp hn) (sqrt_nonneg (n:ℝ))
  rwa [mul_assoc,← sq,sq_sqrt (by positivity)] at hh

theorem eventually_large (hd : 0 < δ) (ht : 0 < T) (hk : 0 < K) :
    ∀ᶠ n in atTop, Large δ T K n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*cap δ T)),
    eventually_root hd K,eventually_root (surplus_pos hd ht) (27*K),
    eventually_root (half_pos (lossMin_pos hd ht)) (heightMax δ T*(9*K))] with n h₁ h₂ h₃ h₄
  exact ⟨hk,h₁,h₂,h₃,h₄⟩

theorem Large.regime [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T) :
    Regime P n (cap δ T) := ⟨h.valid,s.vertices⟩

theorem Large.ready [NeZero ℓ] (s : Large δ T K n) (h : Partners P Q δ T) :
    Ready P Q n (P.τ*Q.τ) (tangent P Q) (prodS P Q) δ (curveMin δ T) (cap δ T) K := by
  refine ⟨h.pairParams,s.regime h.left,s.regime h.right,h.left.mean_lower,s.positive.le,?_,?_⟩
  · intro he
    subst Q
    rw [prodS,P.raw_product]
    linarith only [s.excess,mul_le_mul_of_nonneg_left h.left.phi
      (show (0:ℝ) ≤ n by positivity)]
  · have hk := s.positive
    rw [← mul_assoc 9 K,← mul_assoc]
    refine le_trans ?_ (s.empirical.trans ?_)
    · gcongr
      exact h.height_upper
    · gcongr
      exact h.loss_lower

def empirical [NeZero ℓ] (h : Range P δ T) (K : ℝ) (v : Vertex n ℓ) :=
  pass h.valid (K*√n) v

theorem empirical_measurable [NeZero ℓ] (h : Range P δ T) (K : ℝ) :
    MeasurableSet {v : Vertex n ℓ | Reference.empirical h K v} :=
  pass_measurable h.valid _

theorem Large.window [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    {v : Vertex n ℓ} (hv : Reference.empirical h K v) :
    Reference.window P (deg v) δ (cap δ T) K (T+1) v.1.1 v.2 :=
  window_pass (s.regime h) h.pos h.degree_lo (add_le_add h.degree_hi h.small)
    s.positive.le s.length hv

theorem Large.probability [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T) :
    law P n {v | ¬Reference.empirical h K v} ≤ ENNReal.ofReal (6*(Empirical.cost (cap δ T)/K)) :=
  pass_bound (s.regime h) s.positive

def uniformCost (δ T K : ℝ) :=
  graphCost δ (cap δ T) K (T+1) (curveMin δ T)

theorem uniformCost_pos (hd : 0 < δ) (ht : 0 < T) (K : ℝ) :
    0 < uniformCost δ T K := graphCost_pos hd (curveMin_pos hd ht) _ _ _

end GraphClustering.Reference
end
