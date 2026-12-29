module

public import ReplicateDamping

/-! The smallest-distance bound after integrating the cube and its complement. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l Δ C c R u L d z : ℝ} {y : Fin m → ℝ}
variable {b B : ℝ} {t : Design b B}
variable {J : ℕ} {T k D W : ℝ}

def leadConst (C W : ℝ) (m : ℕ) := (2*C)^m * exp 1 * tailConst m 2 * W^m

def restConst (t : Design b B) (C : ℝ) (m : ℕ) := (2*C)^m * (1 + t.prefactor)

def reserve (m n : ℕ) := (m+2:ℝ) * log n

theorem reserve_eq (m : ℕ) (hn : 0 < n) :
    exp (-reserve m n) * (n:ℝ)^m = ((n:ℝ)^2)⁻¹ := by
  rw [reserve,exp_neg,add_mul,exp_add,exp_natCast_mul,exp_log (by positivity),two_mul,exp_add,
    exp_log (by positivity)]
  field_simp

theorem lead_bound (m J : ℕ) (k u : ℝ) (hC : 0 < C) (hr : 0 < R) (hT : 0 ≤ T)
    (hW : √p*R ≤ W*(1+T)*exp T) (hD : leadConst C W m ≤ D) :
    leading C u (cost m J k) m * ENNReal.ofReal (√p*R)^m ≤
      ENNReal.ofReal (D * ((1+T)^m * core m J T k u)) := by
  have ht := tailConst_pos m 2
  rw [leading,cost_real,ex,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2*C)^m * exp (u+1) * (tailConst m 2 * exp (-cycleTime m J/2 + k)) *
        (W*(1+T)*exp T)^m := by gcongr
    _ = leadConst C W m * ((1+T)^m * core m J T k u) := by
      rw [leadConst,← exp_core,exp_add u,mul_pow (W*(1+T)) _,mul_pow W _]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hD (by unfold core; positivity)

theorem rest_bound (m : ℕ) (hC : 0 < C) (hn : 0 < n) (hp : √p ≤ (n:ℝ))
    (hD : restConst t C m ≤ D) :
    remainder t C (reserve m n) m * ENNReal.ofReal (√p)^m ≤
      ENNReal.ofReal (D * ((n:ℝ)^2)⁻¹) := by
  have := t.prefactor_pos
  rw [remainder,ex,← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc _ (exp _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hD (by positivity : 0 ≤ ((n:ℝ)^2)⁻¹))
  unfold restConst
  rw [← reserve_eq m hn]
  gcongr

theorem fine_integral [NeZero m] (hp : 0 < p) (hn : 0 < n) (hC : 0 < C) (hc : 0 ≤ c)
    (hT : 0 ≤ T) (h : Damping t m n p l C c R u (reserve m n)) (hW : √p*R ≤ W*(1+T)*exp T)
    (hpn : √p ≤ (n:ℝ)) (hd : 0 ≤ D) (hD : leadConst C W m ≤ D) (hD' : restConst t C m ≤ D) :
    (∫⁻ y, (∏ i, envelope l Δ C c n p (y i)) * testBound t R n p (cost m J k) y
        ∂iid m (axis p)) ≤ ENNReal.ofReal (D * fineFactor m n J T k u) := by
  refine (damped_integral hp hC.le hc h _).trans ?_
  rw [fineFactor,mul_add,ENNReal.ofReal_add (by unfold core; positivity) (by positivity)]
  exact add_le_add (lead_bound m J k u hC h.positive hT hW hD) (rest_bound m hC hn hpn hD')


end GraphClustering.Replicate
end
