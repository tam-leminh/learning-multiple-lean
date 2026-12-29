module

public import PressurePoly

/-! Derivatives of the sign polynomial and its logarithmic penalty. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
variable {f : ℝ → ℝ} {d : ℝ}


def energy (ρ c : ℝ) (k : ℕ) (x b : ℝ) :=
  log (poly k x (b*c)) - (k:ℝ)/2*log (penalty ρ x)

def u (ρ x : ℝ) := x^2/(2*penalty ρ x)

theorem deriv_poly (k : ℕ) (c : ℝ) (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => poly (k+1) t (f t*c))
      (((k:ℝ)+1)*top k x (f x*c) + d*c*oddP (k+1) x) x := by
  have hp := ((hasDerivAt_id' x).const_add (1:ℝ)).fun_pow (k+1)
  have hm := ((hasDerivAt_id' x).const_sub (1:ℝ)).fun_pow (k+1)
  refine (((hp.add hm).div_const 2).add
    ((hf.mul_const c).mul ((hp.sub hm).div_const 2))).congr_deriv ?_
  simp only [Pi.sub_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,top,evenP,oddP]
  ring

theorem penalty_pos (hr : 0 < ρ) (x : ℝ) : 0 < penalty ρ x := by unfold penalty; positivity

theorem deriv_penalty (ρ x : ℝ) : HasDerivAt (penalty ρ) (2*x/ρ) x := by
  refine ((((hasDerivAt_id' x).fun_pow 2).div_const ρ).const_add 1).congr_deriv ?_
  norm_num

theorem deriv_u (hr : 0 < ρ) (x : ℝ) : HasDerivAt (u ρ) (x/(penalty ρ x)^2) x := by
  have hp := penalty_pos hr x
  refine (((hasDerivAt_id' x).fun_pow 2).div ((deriv_penalty ρ x).const_mul 2)
    (show 2*penalty ρ x ≠ 0 by positivity)).congr_deriv ?_
  norm_num
  field_simp
  unfold penalty
  field_simp
  ring

theorem deriv_energy (k : ℕ) (hr : 0 < ρ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hb : 0 ≤ f x) (hf : HasDerivAt f d x) :
    HasDerivAt (fun t => energy ρ c (k+1) t (f t))
      (((k:ℝ)+1)*(top k x (f x*c)/poly (k+1) x (f x*c) - x/(ρ+x^2)) +
        d*c*(oddP (k+1) x/poly (k+1) x (f x*c))) x := by
  have hp := poly_pos (k+1) hx (mul_nonneg hb hc)
  have hg := penalty_pos hr x
  refine (((deriv_poly k c hf).log hp.ne').sub
    (((deriv_penalty ρ x).log hg.ne').const_mul (((k+1:ℕ):ℝ)/2))).congr_deriv ?_
  have ht : 2*x/ρ/penalty ρ x = 2*(x/(ρ+x^2)) := by
    unfold penalty
    field_simp
  rw [ht,Nat.cast_add,Nat.cast_one]
  ring

theorem energy_slope (k : ℕ) (hr : 0 < ρ) (hx : 0 ≤ x) (hc : 0 ≤ c)
    (hb : 0 ≤ f x) (hf : HasDerivAt f d x) (hd : 0 ≤ d) :
    ∃ r, HasDerivAt (fun t => energy ρ c (k+1) t (f t)) r x ∧
      r ≤ ((k:ℝ)+1)*((k*x+f x*c)-x/ρ)/(penalty ρ x)^2 + d*c*(((k:ℝ)+1)*x) := by
  refine ⟨_,deriv_energy k hr hx hc hb hf,add_le_add ?_ ?_⟩
  · rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (dlog_bound k hx (mul_nonneg hb hc) hr) (by positivity)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [div_le_iff₀ (poly_pos _ hx (mul_nonneg hb hc))]
    simpa only [Nat.cast_add,Nat.cast_one] using odd_bound (k+1) hx (mul_nonneg hb hc)

end GraphClustering.Pressure
end
