module

public import LikelihoodSignal

/-! The angular estimate for the original pressure calculation. Each
squared radial factor is at most two and the two strengths have product
at most two, so a pressure remainder scales by at most eight. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Likelihood.Original

open Real LocalLaw Reference Probe Angular

variable {n p ℓ : ℕ} {δ T K W H b : ℝ} {P Q : Population ℓ} {w v : E p}

def gain (P Q : Population ℓ) (δ W b H : ℝ) (n : ℕ) (y : ℝ) :=
  (level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H)+8*W)/√n)*y^2

theorem cols_bound (s : Size δ T K b H n p) : (n:ℝ)/(4*b) ≤ p := by
  have hb := s.radial.big
  rw [div_le_iff₀ (by positivity)]
  linarith only [s.radial.aspect, Nat.cast_nonneg (α := ℝ) n]

variable [NeZero ℓ]

theorem beta_sq_bound (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hw : Three.Radial H w) (hv : Three.Radial H v) :
    n * beta P Q n w v ^ 2 ≤ 8 * scaled w v ^ 2 := by
  have u := s.radial
  have he : n * beta P Q n w v ^ 2 =
      P.ν * Q.ν * ‖Three.U w‖^2 * ‖Three.U v‖^2 * scaled w v ^ 2 :=
    coeff_sq w v P.strength.le Q.strength.le u.hn
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hu := mul_le_mul h.strength_le (hw.two u.hp u.cols) (sq_nonneg _) (by norm_num)
  exact (mul_le_mul hu (hv.two u.hp u.cols) (sq_nonneg _) (by norm_num)).trans (by norm_num)

theorem beta_bound (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hw : Three.Radial H w) (hv : Three.Radial H v) :
    |beta P Q n w v| ≤ (4*b)*|scaled w v/√p| := by
  have hb := s.radial.big
  have hn : (0:ℝ) < n := by exact_mod_cast s.radial.hn
  have hp : (0:ℝ) < p := by exact_mod_cast s.radial.hp
  have hm : 8*(p:ℝ) ≤ (4*b)^2*n := by
    calc
      _ ≤ 8 * (b*n) := mul_le_mul_of_nonneg_left s.radial.reverse (by norm_num)
      _ = (8*b)*n := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) hn.le
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, sq_abs, div_pow,
    Real.sq_sqrt hp.le, ← mul_div_assoc, le_div_iff₀ hp]
  apply le_of_mul_le_mul_left _ hn
  calc
    _ = (n * beta P Q n w v ^ 2) * p := (mul_assoc _ _ _).symm
    _ ≤ (8 * scaled w v ^ 2) * p :=
      mul_le_mul_of_nonneg_right (beta_sq_bound s h hw hv) hp.le
    _ = (8 * p) * scaled w v ^ 2 := by ring
    _ ≤ (4*b)^2*n * scaled w v ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
    _ = _ := by ring

theorem gain_bound (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hw : Three.Radial H w) (hv : Three.Radial H v) (hW : 0 ≤ W) :
    n * prodS P Q * beta P Q n w v ^ 2 / 2 + W * (n * beta P Q n w v ^ 2) / √n ≤
      gain P Q δ W b H n (scaled w v) := by
  have u := s.radial
  have hb := u.big
  have hH := u.pos
  have ha := hw.compare u.hn u.hp hb u.aspect hH.le
  have hd := hv.compare u.hn u.hp hb u.aspect hH.le
  have he : n * beta P Q n w v ^ 2 =
      P.ν * Q.ν * ‖Three.U w‖^2 * ‖Three.U v‖^2 * scaled w v ^ 2 :=
    coeff_sq w v P.strength.le Q.strength.le u.hn
  have hu := Three.radial_factor (sq_nonneg _) (hw.two u.hp u.cols)
    (sq_nonneg _) (hv.two u.hp u.cols) (abs_le.mp ha).2 (abs_le.mp hd).2
    (by positivity) (contribution_range h).1 (contribution_range h).2
    (sub_nonpos.mpr (le_refl _)) le_rfl
  have hm : n * prodS P Q * beta P Q n w v ^ 2 / 2 ≤
      (level P/2 - δ/4 * gap P Q ^ 2 + (3*(b*H))/√n) * scaled w v ^ 2 := by
    calc
      _ = (n * beta P Q n w v ^ 2) * prodS P Q / 2 := by ring
      _ = (‖Three.U w‖^2 * ‖Three.U v‖^2 * contribution P Q) * scaled w v ^ 2 := by
        rw [he, contribution]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (hu.trans (add_le_add (separation h) (le_of_eq (by ring)))) (sq_nonneg _)
  have hr := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (beta_sq_bound s h hw hv) hW) (Real.sqrt_nonneg (n:ℝ))
  exact (add_le_add hm hr).trans_eq (by unfold gain; ring)

end GraphClustering.Likelihood.Original
end
