module

public import PressureOriginalMesh
public import PressureOriginalMeshFar
public import PressureOriginalPair

/-! Use the histogram bound and then remove the overlap constraint. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {ρ τ σ δ K L h₀ ω₀ : ℝ}

def localCost (δ K L h₀ : ℝ) :=
  (12/(share δ/4))^3 * exp (4*K^2/(1-tanh (h₀/2))) * meshConstant δ L

def farCost (δ K : ℝ) (l : ℕ) :=
  (12/(share δ/4))^3 * exp (2*K*√l)

theorem localCost_pos (hd : 0 < δ) (K L h₀ : ℝ) : 0 < localCost δ K L h₀ := by
  have := share_pos hd
  unfold localCost meshConstant
  positivity

theorem farCost_pos (hd : 0 < δ) (K : ℝ) (l : ℕ) : 0 < farCost δ K l := by
  have := share_pos hd
  unfold farCost
  positivity

theorem pairing_local (hn : 0 < n) (hradius : 1/√n ≤ h₀/2)
    (hl : 0 < l) (hL : (l:ℝ) ≤ L*n) (hm : 2*m = l) (hI : Fintype.card I = l)
    (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : δ ≤ ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ)
    (hω : |avg (emp l (hist g)) spin| ≤ tanh (h₀/2)) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      localCost δ K L h₀ * √n * ∫ h in Set.Icc (-h₀) h₀, exp (G ρ m g h) := by
  have hp := hd.trans_le hr
  obtain ⟨z,hc⟩ := center_exists hp (hω.trans (tanh_lt_one _).le)
  have hz := abs_lt.mp (show |z| < 1 by linarith [hc.1])
  refine (histogram_at _ (tanh_lt_one (h₀/2)) hl hm hI g hb hd ht hs hp hr' he hc).trans ?_
  have hv := value_tanh hp hm hI g (artanh z)
  rw [Real.tanh_artanh hz] at hv
  rw [hv,histCost,loss,ite_eq_left hω,localCost,mul_assoc _ (meshConstant δ L),
    mul_assoc _ (meshConstant δ L * √n)]
  have := share_pos hd
  exact mul_le_mul_of_nonneg_left (mesh hn hradius hd hr hr' hl hL hm g hc hω) (by positivity)

theorem pairing_far (h₀ : ω₀ < 1) (hl : 0 < l) (hm : 2*m = l)
    (hI : Fintype.card I = l) (g : I → Color)
    (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : δ ≤ ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ)
    (hω : ω₀ < |avg (emp l (hist g)) spin|) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      farCost δ K l * ∑ h ∈ farCenters ρ ω₀ l, exp (G ρ m g h) := by
  have hp := hd.trans_le hr
  obtain ⟨z,hc⟩ := center_exists hp (avg_spin (emp_nonneg _ _) (emp_sum hl ((hist_sum g).trans hI)))
  have hz := abs_lt.mp (show |z| < 1 by linarith [hc.1])
  refine (histogram_at ω₀ h₀ hl hm hI g hb hd ht hs hp hr' he hc).trans ?_
  have hv := value_tanh hp hm hI g (artanh z)
  rw [Real.tanh_artanh hz] at hv
  rw [hv,histCost,loss,ite_eq_right hω.not_ge]
  exact mul_le_mul_of_nonneg_left (far_sum hp (by linarith) hl hI g hc hω) (farCost_pos hd K l).le

/-- Expected pairing weight bounded by a fixed local integral plus the finite tail.
The integration domain and the finite set are independent of both sign vectors. -/
theorem pairing_bound (hn : 0 < n) (hradius : 1/√n ≤ h₀/2)
    (hl : 0 < l) (hL : (l:ℝ) ≤ L*n) (hm : 2*m = l) (hI : Fintype.card I = l)
    (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : δ ≤ ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      localCost δ K L h₀ * √n * (∫ h in Set.Icc (-h₀) h₀, exp (G ρ m g h)) +
      farCost δ K l * ∑ h ∈ farCenters ρ (tanh (h₀/2)) l, exp (G ρ m g h) := by
  rcases le_or_gt |avg (emp l (hist g)) spin| (tanh (h₀/2)) with hω|hω
  · exact (pairing_local hn hradius hl hL hm hI g hb hd ht hs hr hr' he hω).trans
      (le_add_of_nonneg_right (mul_nonneg (farCost_pos hd K l).le
        (sum_nonneg fun _ _ => (exp_pos _).le)))
  · exact (pairing_far (tanh_lt_one _) hl hm hI g hb hd ht hs hr hr' he hω).trans
      (le_add_of_nonneg_left (mul_nonneg
        (mul_nonneg (localCost_pos hd K L h₀).le (sqrt_nonneg _))
        (integral_nonneg fun _ => (exp_pos _).le)))

end GraphClustering.PairCount.Original
end
