module

public import PairEstimate

/-! A uniform second-order bound for the logarithm in the pairing estimate. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}
variable {w : ℝ}


theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x - log y ≤ (x-y)/y := by
  rw [← Real.log_div hx.ne' hy.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by field_simp)

theorem log_quadratic {x y : ℝ} (hd : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    log x - log y ≤ (x-y)/x + (x-y)^2/δ^2 := by
  have hx' := hd.trans_le hx
  have hy' := hd.trans_le hy
  refine (log_tangent hx' hy').trans ?_
  rw [show (x-y)/y = (x-y)/x + (x-y)^2/(x*y) by field_simp; ring]
  gcongr
  rw [sq]
  gcongr

theorem factor_difference (hd : 0 < δ) (hz : |z| ≤ 1-δ) (hw : |w| ≤ 1-δ)
    (i : Color) :
    log (factor z i) - log (factor w i) ≤
      (z-w)*(spin i / factor z i) + (z-w)^2/δ^2 := by
  refine (log_quadratic hd (factor_range hd hz i).1 (factor_range hd hw i).1).trans_eq ?_
  rw [show factor z i - factor w i = (z-w)*spin i by unfold factor; ring,
    mul_pow,spin_sq,mul_one,mul_div_assoc]

theorem penalty_difference (hr : 0 < ρ) (z w : ℝ) :
    log (penalty ρ w) - log (penalty ρ z) ≤ (w^2-z^2)/(ρ+z^2) := by
  have hp (t : ℝ) : 0 < penalty ρ t := by unfold penalty; positivity
  refine (log_tangent (hp w) (hp z)).trans_eq ?_
  unfold penalty
  field_simp
  ring

theorem center_moment (hr : 0 < ρ) (hr' : ρ < 1) (hh : ∑ i, a i = 1)
    (hc : Center ρ (avg a spin) z) : moment a (factor z) spin = z/(ρ+z^2) := by
  have hz := hc.1.trans_lt hr'
  have hd : 0 < 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  have hp : 0 < ρ+z^2 := by positivity
  have he : avg a spin = (1+ρ)*z/(ρ+z^2) := (eq_div_iff hp.ne').mpr hc.2
  have ho : avg a 1 = 1 := by simpa [avg] using hh
  have hh' : (fun i => spin i * spin i) = (1 : Color → ℝ) := by
    ext i
    exact (sq (spin i)).symm.trans (spin_sq i)
  rw [factor_moment a _ hz,hh',ho,he]
  field_simp
  ring

theorem center_sum (hr : 0 < ρ) (hr' : ρ < 1)
    (hl : 0 < l) (hI : Fintype.card I = l) (g : I → Color)
    (hc : Center ρ (avg (emp l (hist g)) spin) z) :
    ∑ i, spin (g i) / factor z (g i) = z/(ρ+z^2) * l := by
  have hu := center_moment hr hr' (emp_sum hl ((hist_sum g).trans hI)) hc
  have hv : avg (emp l (hist g)) (fun c => spin c / factor z c) =
      moment (emp l (hist g)) (factor z) spin := by
    exact sum_congr rfl fun i _ => by rw [div_mul_eq_mul_div,mul_div_assoc]
  rw [avg_emp,hu] at hv
  exact (div_eq_iff (by positivity : (l:ℝ) ≠ 0)).mp hv

theorem value_difference (hd : 0 < δ) (hr : δ ≤ ρ) (hr' : ρ ≤ 1-δ)
    (hl : 0 < l) (hm : 2*m = l) (hI : Fintype.card I = l) (g : I → Color)
    (hc : Center ρ (avg (emp l (hist g)) spin) z) (hw : |w| ≤ ρ) :
    value ρ m g z - value ρ m g w ≤
      (l:ℝ)*(z-w)^2*(1/δ^2+1/(2*δ)) := by
  have hr₀ := hd.trans_le hr
  have hz := hc.1.trans hr'
  have hu := sum_le_sum (s := univ) fun (i : I) _ =>
    factor_difference hd hz (hw.trans hr') (g i)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,center_sum hr₀ (by linarith) hl hI g hc,
    sum_const,card_univ,hI,nsmul_eq_mul] at hu
  have hp := mul_le_mul_of_nonneg_left (penalty_difference hr₀ z w)
    (by positivity : (0:ℝ) ≤ m)
  have hm' : 2*(m:ℝ) = l := by exact_mod_cast hm
  have he : (z-w)*(z/(ρ+z^2)*l)+(l:ℝ)*((z-w)^2/δ^2)+
      (m:ℝ)*((w^2-z^2)/(ρ+z^2)) = (l:ℝ)*(z-w)^2*(1/δ^2+1/(2*(ρ+z^2))) := by
    rw [← hm']
    field_simp
    ring
  unfold value
  refine le_trans (b := (l:ℝ)*(z-w)^2*(1/δ^2+1/(2*(ρ+z^2)))) ?_ ?_
  · linarith only [hu,hp,he]
  · have h : δ ≤ ρ+z^2 := by nlinarith
    gcongr

end GraphClustering.PairCount
end
