module

public import PressurePaperMeshBase
public import PressurePaperPair

/-! Converting the histogram estimate to a local integral and a finite sum. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Real MeasureTheory
open GraphClustering.PairCount.Original (G value_tanh meshConstant far_sum farCenters)
open scoped Classical
namespace GraphClustering.PairCount.Paper

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {ρ τ σ δ K L h₀ : ℝ}

/-- Both integration ranges depend only on the total degree and model bounds.
The histogram estimate can therefore be averaged over the signs afterwards. -/
theorem pairing_bound (hn : 0 < n) (hradius : 1/√n ≤ h₀/2)
    (hl : 0 < l) (hL : (l:ℝ) ≤ L*n) (hm : 2*m = l) (hI : Fintype.card I = l)
    (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : δ ≤ ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) :
    permutationMass m (interaction τ σ) g / l.factorial ≤
      localCost δ K L h₀ * √n * (∫ h in Set.Icc (-h₀) h₀, exp (G ρ m g h)) +
      farCost δ K l * ∑ h ∈ farCenters ρ (tanh (h₀/2)) l, exp (G ρ m g h) := by
  have hp := hd.trans_le hr
  obtain ⟨z,hz⟩ := center_exists hp (avg_spin (emp_nonneg _ _) (emp_sum hl ((hist_sum g).trans hI)))
  have hv := value_tanh hp hm hI g (artanh z)
  rw [Real.tanh_artanh (abs_lt.mp (show |z| < 1 by linarith [hz.1]))] at hv
  refine (histogram_at _ (tanh_lt_one (h₀/2)) hl hm hI g hb hd ht hs hp hr' he hz).trans ?_
  rw [hv,histCost]
  have hc := (farCost_pos hd K l).le
  split
  · rename_i hω
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg hc
      (Finset.sum_nonneg fun _ _ => (exp_pos _).le)))
    rw [localCost,mul_assoc _ (meshConstant δ L),mul_assoc _ (meshConstant δ L * √n)]
    exact mul_le_mul_of_nonneg_left (Original.mesh hn hradius hd hr hr' hl hL hm g hz hω)
      (coreCost_pos K hd (Real.tanh_lt_one _)).le
  · rename_i hω
    have h₁ := mul_nonneg (localCost_pos hd K L h₀).le (sqrt_nonneg (n:ℝ))
    refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg h₁
      (integral_nonneg fun _ => (exp_pos _).le)))
    exact mul_le_mul_of_nonneg_left (far_sum hp (by linarith) hl hI g hz (not_le.mp hω)) hc

end GraphClustering.PairCount.Paper
end
