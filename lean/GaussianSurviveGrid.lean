module

public import Lemma16Second

/-! Remove a fixed number of observations so that the common Gaussian
variance fits inside the elapsed time. The retained indices occupy at least
one quarter of a sufficiently long horizon. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GaussianSurvive


open Real BrownianBelow
open scoped NNReal

variable {t : ℕ → ℝ≥0} {J j q n h : ℕ} {c C : ℝ}

theorem upper (hv : Grid t J c C) (hj : j ≤ q) (hq : q ≤ J) :
    (t q:ℝ) - t j ≤ C * ((q:ℝ)-j) := by
  induction q with
  | zero =>
    obtain rfl : j = 0 := by omega
    simp
  | succ i ih =>
    rcases hj.eq_or_lt with rfl | hi
    · simp
    · rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih (by omega) (by omega),(hv.gap i hq).2]

theorem shift_grid (hv : Grid t J c C) (hq : q+n ≤ J) :
    Grid (fun i => t (q+i) - t q) n c C := by
  refine ⟨hv.positive,by simp,?_⟩
  intro i hi
  rw [NNReal.coe_sub (hv.mono (Nat.le_add_right q _) (by omega)),
    NNReal.coe_sub (hv.mono (Nat.le_add_right q _) (by omega)),sub_sub_sub_cancel_right,
    ← Nat.add_assoc]
  exact hv.gap (q+i) (by omega)

def index (q n J : ℕ) (hq : q+n ≤ J) (i : Fin (n+1)) : Fin (J+1) :=
  ⟨q+i,by omega⟩

theorem split_grid (hv : Grid t J c C) (hq : j+h+n ≤ J) (D : ℝ≥0)
    (hd : (D:ℝ) ≤ c*h) :
    ∃ (s : ℝ≥0) (v : ℕ → ℝ≥0), Grid v n c C ∧ (s:ℝ) ≤ C*h ∧
      ∀ (i k : Fin (n+1)),
        (min (t (index (j+h) n J hq i)) (t (index (j+h) n J hq k)) : ℝ≥0).val =
          ((t j + D : ℝ≥0):ℝ) + ((s:ℝ) + (min (v i) (v k) : ℝ≥0).val) := by
  have hg : t j + D ≤ t (j+h) := by
    rw [← NNReal.coe_le_coe,NNReal.coe_add]
    have hl := hv.lower (Nat.le_add_right j h) (by omega)
    rw [Nat.cast_add] at hl
    linarith only [hl,hd]
  let s := t (j+h) - (t j + D)
  let v := fun i => t (j+h+i) - t (j+h)
  refine ⟨s,v,shift_grid hv hq,?_,?_⟩
  · have hu := upper hv (Nat.le_add_right j h) (by omega)
    rw [Nat.cast_add] at hu
    unfold s
    rw [NNReal.coe_sub hg,NNReal.coe_add]
    linarith only [hu,NNReal.coe_nonneg D]
  · intro i k
    have he (z : Fin (n+1)) : t (index (j+h) n J hq z) = (t j + D) + s + v z := by
      rw [show t j + D + s = t (j+h) from add_tsub_cancel_of_le hg]
      exact (add_tsub_cancel_of_le (hv.mono (Nat.le_add_right (j+h) z.val) (by omega))).symm
    rw [he i,he k,min_add_add_left]
    change ((t j + D + s + min (v i) (v k) : ℝ≥0):ℝ) = _
    rw [NNReal.coe_add,NNReal.coe_add,add_assoc]
    rfl

theorem envelope_bound (K y : ℝ) (T D s : ℝ≥0)
    (hJ : 0 < J) (hn : J ≤ 4*n) (hs : (s:ℝ) ≤ C*h) :
    (2*K/√(n:ℝ))^2 * exp (y + ((T+D:ℝ≥0):ℝ)/2 + s/4) ≤
      16*K^2 * exp (D/2 + C*h/4) / J * exp (y + T/2) := by
  have hn' : 0 < n := by omega
  have hn'' : (J:ℝ) ≤ 4*n := by exact_mod_cast hn
  rw [NNReal.coe_add,div_pow,sq_sqrt (by positivity)]
  have he : exp (y + ((T:ℝ)+D)/2 + s/4) ≤ exp (D/2 + C*h/4) * exp (y + T/2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)
  have hk : (2*K)^2 / n ≤ 16*K^2 / (J:ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hn'' (sq_nonneg K)]
  refine (mul_le_mul hk he (by positivity) (by positivity)).trans_eq ?_
  ring

end GraphClustering.GaussianSurvive
end
