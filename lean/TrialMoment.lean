module

public import TrialBase

/-! A signed square exponential moment for the two regimes of the noisy queries. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {r s v V u ψ x w g : ℝ}

/-- The negative sign tests growth. The positive sign tests contraction. -/
def χ (q : Bool) : ℝ := if q then -1 else 1
def driftCost (q : Bool) (v₀ V : ℝ) : ℝ := if q then -v₀/2 else 3*V
def band (q : Bool) (r s : ℝ) : Prop := if q then near r s else far r s

def envelope (q : Bool) (r s u x z : ℝ) :=
  (χ q + r/20) * (s*x + z)^2 + r/100*(x^2 + u^2)

theorem signed_error (q : Bool) {e z : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (he : |e| ≤ r/100*(|x| + u)) :
    χ q * (s*x + z + e)^2 ≤ envelope q r s u x z := by
  have hsq : e^2 ≤ r^2/5000*(x^2+u^2) := by
    have h := pow_le_pow_left₀ (abs_nonneg e) he 2
    rw [sq_abs,mul_pow] at h
    have h' : (|x| + u)^2 ≤ 2*(x^2+u^2) := by
      nlinarith [sq_abs x,sq_nonneg (|x|-u)]
    exact h.trans ((mul_le_mul_of_nonneg_left h' (sq_nonneg _)).trans_eq (by ring))
  have hsq' : r*e^2 ≤ e^2 := mul_le_of_le_one_left (sq_nonneg _) hr'
  have hpos : 0 ≤ r^2*(x^2+u^2) := by positivity
  unfold envelope χ
  split
  · apply le_of_mul_le_mul_left _ hr
    nlinarith only [sq_nonneg (r*(s*x+z) + 20*e),hsq,hpos,mul_nonneg hr.le (sq_nonneg e)]
  · apply le_of_mul_le_mul_left _ hr
    nlinarith only [sq_nonneg (r*(s*x+z) - 20*e),hsq,hpos,hsq']

theorem tilt_square (a b : ℝ) (ha : a ≤ 1/4) :
    (∫⁻ x, ex (a * (x^2 - 1) + b*x) ∂gaussianReal 0 1) ≤ ex (4*a^2 + b^2) := by
  have h := tilt_exact a b (by linarith)
  rw [ex_int (h.trans_ne (exp_pos _).ne'),h]
  exact ex_mono (tilt_bound _ _ ha)

/-- Completing the square with either sign of tilt. -/
theorem gaussian_envelope (A m t : ℝ) (hw : 0 ≤ w) (hg : g^2*w = v*r)
    (ha : A*(v*r) ≤ 1/4) :
    (∫⁻ z, ex (A*(m+g*z)^2 + t) ∂gaussianReal 0 w.toNNReal) ≤
      ex ((A + 4*A^2*v*r)*m^2 + (A + 4*A^2*v*r)*(v*r) + t) := by
  have hl : (gaussianReal 0 1).map (fun z => √w*z) = gaussianReal 0 w.toNNReal := by
    rw [gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1
    exact NNReal.eq (by simp [Real.sq_sqrt hw,Real.coe_toNNReal _ hw])
  let a := A*(v*r)
  let b := 2*A*m*g*√w
  have hm := ex_shift (b := A*m^2 + a + t) (tilt_square a b ha)
  rw [← hl,lintegral_map (mex (by fun_prop)) (by fun_prop)]
  refine le_trans (le_of_eq ?_) (hm.trans_eq ?_)
  · apply lintegral_congr
    intro z
    apply congrArg ex
    unfold a b
    rw [show v*r = g^2*(√w)^2 by rw [Real.sq_sqrt hw,hg]]
    ring
  apply congrArg ex
  unfold a b
  rw [mul_pow _ (√w), Real.sq_sqrt hw, mul_assoc (4*A^2) v r, ← hg]
  ring

variable {v₀ : ℝ}

theorem quadratic_bound (q : Bool) (hr : 0 < r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hband : band q r s) :
    (χ q + r/10)*s^2 + r/100 ≤ χ q - r/2 := by
  cases q
  · change s ≤ 1 - r at hband
    change (1 + r/10)*s^2 + r/100 ≤ (1:ℝ) - r/2
    have hs' : s^2 ≤ 1 - r := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hs' (by positivity : 0 ≤ 1+r/10),hr,sq_nonneg r]
  · change near r s at hband
    change (-1 + r/10)*s^2 + r/100 ≤ (-1:ℝ) - r/2
    have hs' : 1 + 4*r/5 ≤ s^2 := by nlinarith [hband.1]
    nlinarith only [mul_le_mul_of_nonpos_left hs' (by linarith : -1+r/10 ≤ 0),hr,mul_le_mul_of_nonneg_left hr' hr.le]

theorem constant_bound (q : Bool) (hr : 0 < r) (hr' : r ≤ 1)
    (hu : u^2 ≤ v₀) (hv : v₀ ≤ v) (hV : v ≤ V) :
    (χ q + r/10)*(v*r) + r/100*u^2 ≤ driftCost q v₀ V*r := by
  have hrv : r*v ≤ v := mul_le_of_le_one_left ((sq_nonneg u).trans (hu.trans hv)) hr'
  rw [show (χ q + r/10)*(v*r) + r/100*u^2 =
    ((χ q + r/10)*v + u^2/100)*r by ring]
  apply mul_le_mul_of_nonneg_right _ hr.le
  cases q <;> simp only [χ,driftCost,Bool.false_eq_true,ite_false,ite_true] <;> nlinarith

theorem tilt_coeff (q : Bool) (hr : 0 < r) (hr' : r ≤ 1)
    (hv : 0 ≤ v) (hp : 0 < ψ) (hψ : ψ*v ≤ 1/100) :
    let A := ψ*(χ q + r/20)
    A*(v*r) ≤ 1/4 ∧ A + 4*A^2*v*r ≤ ψ*(χ q + r/10) := by
  let z := χ q + r/20
  have hz : -1 ≤ z ∧ z ≤ 21/20 := by
    unfold z χ
    split <;> constructor <;> linarith
  have hz' : z^2 ≤ 5/4 := by nlinarith [hz.1,hz.2]
  have hh := mul_le_mul hψ hz' (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/100)
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ ψ*r by positivity)
  have h3 := mul_le_mul_of_nonneg_left hz.2 (show 0 ≤ ψ*v*r by positivity)
  dsimp only
  unfold z at h1 h3
  constructor
  · linarith only [h3,mul_le_mul_of_nonneg_right hψ hr.le,hr']
  · linarith only [h1]

/-- The one-step moment bound integrates against the full conditional Gaussian law. -/
theorem run_moment (q : Bool) (hr : 0 < r) (hr' : r ≤ 1)
    (hs : 0 ≤ s) (hband : band q r s) (hu : u^2 ≤ v₀) (hv : v₀ ≤ v) (hV : v ≤ V)
    (hp : 0 < ψ) (hψ : ψ*V ≤ 1/100) (hw : 0 ≤ w) (hg : g^2*w = v*r) (x : ℝ) :
    (∫⁻ z, ex (ψ*envelope q r s u x (g*z)) ∂gaussianReal 0 w.toNNReal) ≤
      ex (ψ*((χ q - r/2)*x^2 + driftCost q v₀ V*r)) := by
  have hv' := (sq_nonneg u).trans (hu.trans hv)
  have hh := tilt_coeff q hr hr' hv' hp ((mul_le_mul_of_nonneg_left hV hp.le).trans hψ)
  refine le_trans (le_of_eq ?_)
    ((gaussian_envelope _ (s*x) (ψ*(r/100)*(x^2+u^2)) hw hg hh.1).trans (ex_mono ?_))
  · apply lintegral_congr
    intro z
    apply congrArg ex
    unfold envelope
    ring
  have h1 := mul_le_mul_of_nonneg_right hh.2 (sq_nonneg (s*x))
  have h2 := mul_le_mul_of_nonneg_right hh.2 (show 0 ≤ v*r by positivity)
  have h3 := mul_le_mul_of_nonneg_left (constant_bound q hr hr' hu hv hV) hp.le
  have h4 := mul_le_mul_of_nonneg_left (quadratic_bound q hr hr' hs hband)
    (show 0 ≤ ψ*x^2 by positivity)
  linarith only [h1,h2,h3,h4]

end GraphClustering.TrialSearch
end
