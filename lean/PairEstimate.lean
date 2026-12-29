module

public import PairRoot

/-! The weighted pairing bound for lik:hist, uniform over the entire range of overlaps. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}


def cost (δ K : ℝ) := (12/share δ)^3 * exp (8*K^2/δ^2)

def value (ρ : ℝ) (m : ℕ) (g : I → Color) (z : ℝ) :=
  (∑ i, log (factor z (g i))) - m * log (penalty ρ z)

theorem avg_emp {g : I → Color} (l : ℕ) (f : Color → ℝ) :
    avg (emp l (hist g)) f = (∑ i, f (g i))/l := by
  rw [avg,hist_add g f,sum_div]
  exact sum_congr rfl fun c _ => by rw [emp,nsmul_eq_mul,div_mul_eq_mul_div]

theorem normalizer_power (hh : ∑ i, a i = 1) (hb : Balanced a (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg a spin) z)
    (hl : 0 < l) (hm : 2*m = l)
    (hn : 0 < normalizer a (factor z) (interaction τ σ)) :
    normalizer a (factor z) (interaction τ σ) ^ m ≤
      exp (8*K^2/δ^2 - m * log (penalty ρ z)) := by
  have h := normalizer_le hh hb hd ht hs hr hr' he hc
  obtain ⟨h₁,h₂⟩ := penalty_range hr (by linarith) hc.1
  have hp : 0 < penalty ρ z := by linarith
  have hu : normalizer a (factor z) (interaction τ σ) * penalty ρ z - 1 ≤
      4*(2*(K/√l)/δ)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_right h hp.le,
      inv_mul_cancel₀ hp.ne',mul_le_mul_of_nonneg_right h₂ (sq_nonneg (2*(K/√l)/δ))]
  have hv := mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos (mul_pos hn hp)).trans hu)
    (by positivity : (0:ℝ) ≤ m)
  have hj : (m:ℝ) * (4*(2*(K/√l)/δ)^2) = 8*K^2/δ^2 := by
    rw [div_pow,mul_pow (2:ℝ),div_pow,Real.sq_sqrt (by positivity)]
    have hm' : 2*(m:ℝ) = l := by exact_mod_cast hm
    field_simp
    rw [← hm']
    ring
  rw [hj,Real.log_mul hn.ne' hp.ne'] at hv
  rw [← exp_log hn,← exp_natCast_mul]
  exact exp_le_exp.mpr (by linarith)

theorem pairing_estimate (hl : 0 < l) (hm : 2*m = l) (hI : Fintype.card I = l)
    (g : I → Color) (hb : Balanced (emp l (hist g)) (K/√l))
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) :
    ∃ z, Center ρ (avg (emp l (hist g)) spin) z ∧
      permutationMass m (interaction τ σ) g ≤
        (l.factorial:ℝ)*cost δ K * exp (value ρ m g z) := by
  have hh := emp_sum hl ((hist_sum g).trans hI)
  obtain ⟨z,hc⟩ := center_exists hr (avg_spin (emp_nonneg _ _) hh)
  refine ⟨z,hc,?_⟩
  have hz := hc.1.trans hr'
  obtain ⟨hn,hp⟩ := tilt_pair (emp_nonneg _ _) hh hd ht hs hz
  have hf (c : Color) : 0 < factor z c := hd.trans_le (factor_range hd hz c).1
  refine (permutation_bound (by decide) hl hm hI g (interaction τ σ) hf hn hp).trans ?_
  have h := normalizer_power hh hb hd ht hs hr hr' he hc hl hm hn
  have hs' := share_pos hd
  rw [undo,← hist_prod,show ∏ i, factor z (g i) = exp (∑ i, log (factor z (g i))) by
    rw [Real.exp_sum]; exact prod_congr rfl fun i _ => (exp_log (hf _)).symm]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (exp_pos _).le)
    (by positivity : 0 ≤ (l.factorial:ℝ)*(12/share δ)^3)).trans_eq ?_
  rw [cost,value,← exp_add,← mul_assoc, mul_assoc ((l.factorial:ℝ)*_),← exp_add]
  congr 2
  ring

end GraphClustering.PairCount
end
