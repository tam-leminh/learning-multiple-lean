module

public import PressureOriginalMuDeriv
public import PressureOriginalMax
public import ReferenceClass

/-! Instantiation for the mixed Poisson degree law. The constants are uniform in the number and relative weights of propensity classes. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {w c : ℕ → ℝ} {a b h x y D R : ℝ}


open GraphClustering.LocalLaw (Population)
open MeasureTheory GraphClustering.Degree GraphClustering.Reference

variable {ℓ : ℕ} {δ T : ℝ} {X Y : Population ℓ}

/-- The additional quadratic coefficient in the pressure. -/
def coefficient (X Y : Population ℓ) :=
  X.D * (X.τ*Y.τ) * joint X Y^2 / (1-cg X.η*(X.τ*Y.τ))

def coefficientMin (δ T : ℝ) := δ*δ*lowerJ δ T^2
def coefficientMax (δ T : ℝ) := T*16/δ

def uniformRate (δ T R : ℝ) :=
  lowerMoment δ T^2 / cosh R^2 / (1+4/coefficientMin δ T)^2 / (coefficientMax δ T + 4)

theorem coefficientMin_pos (hd : 0 < δ) (ht : 0 < T) : 0 < coefficientMin δ T :=
  mul_pos (mul_pos hd hd) (pow_pos (lowerJ_pos hd ht) 2)

theorem coefficientMax_pos (hd : 0 < δ) (ht : 0 < T) : 0 < coefficientMax δ T :=
  div_pos (mul_pos ht (by norm_num)) hd

theorem uniformRate_pos (hd : 0 < δ) (ht : 0 < T) (R : ℝ) : 0 < uniformRate δ T R := by
  have := coefficientMin_pos hd ht
  have := coefficientMax_pos hd ht
  have := cosh_pos R
  unfold uniformRate lowerMoment
  positivity

theorem loading_cap (X : Population ℓ) (i : Fin ℓ) : X.triple.1 i ≤ 2 := by
  have hi : Integrable (fun t : ℝ => t) (X.b i) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable 2 ?_
    filter_upwards [X.support i] with t ht
    simpa only [Real.norm_eq_abs,abs_of_nonneg ht.1] using ht.2
  change (∫ t, t ∂X.b i) ≤ 2
  simpa using integral_mono_ae hi (integrable_const (μ := X.b i) (2:ℝ))
    ((X.support i).mono fun _ ht => ht.2)

variable [NeZero ℓ]

theorem coefficient_bounds (H : Partners X Y δ T) :
    coefficientMin δ T ≤ coefficient X Y ∧ coefficient X Y ≤ coefficientMax δ T := by
  have hd := H.left.pos
  have ht := zero_lt_one.trans_le H.left.big
  have hj := lowerJ_pos hd ht
  obtain ⟨d,hd',hX⟩ := H.left.box
  have hc := mul_nonneg (cg_pos hd' hX).le H.sign.le
  have hden : δ ≤ 1-cg X.η*(X.τ*Y.τ) := by linarith only [H.subcritical]
  have h1 := H.product.2.trans (sub_le_self _ hd.le)
  have h2 : joint X Y^2 ≤ 16 :=
    (pow_le_pow_left₀ H.positive_J.le H.bounds_J.2 2).trans (by norm_num)
  constructor
  · refine le_trans ?_ (le_div_self (mul_nonneg (mul_nonneg X.degree_pos.le H.sign.le)
      (sq_nonneg _)) (hd.trans_le hden) (sub_le_self _ hc))
    unfold coefficientMin
    exact mul_le_mul (mul_le_mul H.left.mean_lower H.product.1 hd.le X.degree_pos.le)
      (pow_le_pow_left₀ hj.le H.bounds_J.1 2) (sq_nonneg _) (mul_nonneg X.degree_pos.le H.sign.le)
  · exact div_le_div₀ (by positivity) (mul_le_mul
      ((mul_le_of_le_one_right X.degree_pos.le h1).trans H.left.degree_hi)
      h2 (sq_nonneg _) ht.le) hd hden

theorem coefficient_pos (H : Partners X Y δ T) : 0 < coefficient X Y :=
  (coefficientMin_pos H.left.pos (zero_lt_one.trans_le H.left.big)).trans_le (coefficient_bounds H).1

theorem degree_one (H : Partners X Y δ T) :
    lowerMoment δ T^2 ≤ mass X.η 1 * crossR X.η X.triple Y.triple 1 := by
  obtain ⟨d,hd,hX⟩ := H.left.box
  have hx := mass_one_lower hd hX H.left.pos H.left.lower H.left.admissible
  have hy := mass_one_lower hd hX H.left.pos H.left.lower H.admissible
  have hm : mass X.η 1 ≤ 1 := le_hasSum (mass_hasSum hX) 1 (fun k _ => (mass_pos hd hX k).le)
  have ha := mul_le_of_le_one_left (avg_nonneg hd hX H.admissible.r_nonneg 1) hm
  have hl : 0 ≤ lowerMoment δ T := by
    unfold lowerMoment
    have := H.left.pos
    positivity
  rw [sq,crossR,← mul_assoc]
  exact mul_le_mul hx (hy.trans ha) hl (hl.trans hx)

theorem population_law (H : Partners X Y δ T) :
    Law (mass X.η) (crossR X.η X.triple Y.triple) (coefficient X Y) := by
  obtain ⟨d,hd,hX⟩ := H.left.box
  refine ⟨mass_hasSum hX,fun k => (mass_pos hd hX k).le,mass_pos hd hX 1,
    fun k => mul_nonneg (avg_nonneg hd hX H.left.admissible.r_nonneg k)
      (avg_nonneg hd hX H.admissible.r_nonneg k),?_,?_,?_,coefficient_pos H⟩
  · have hh : 0 < lowerMoment δ T := by
      unfold lowerMoment
      have := H.left.pos
      positivity
    exact pos_of_mul_pos_right ((pow_pos hh 2).trans_le (degree_one H)) (mass_pos hd hX _).le
  · intro k
    have hx := (avg_sq_le hd hX H.left.admissible k).trans (avg_le hd hX (loading_cap X) k)
    have hy := (avg_sq_le hd hX H.admissible k).trans (avg_le hd hX (loading_cap Y) k)
    unfold crossR
    linarith only [hx,hy,sq_nonneg (avg X.η X.triple.2.1 k - avg X.η Y.triple.2.1 k)]
  · exact ((mass_first_hasSum X.η).congr_fun (g := fun k => mass X.η k*k)
      (fun k => mul_comm ..)).summable

theorem population_moments (H : Partners X Y δ T) :
    Moments (mass X.η) (crossR X.η X.triple Y.triple) X.D (X.τ*Y.τ)
      (coefficient X Y) (cg X.η) (joint X Y) := by
  obtain ⟨d,hd,hX⟩ := H.left.box
  refine ⟨H.sign,X.degree_pos,H.positive_J,?_,?_,?_,
    H.subcritical.trans_lt (sub_lt_self _ H.left.pos),rfl⟩
  · rw [← X.mean_eq]
    exact (mass_first_hasSum X.η).congr_fun (fun k => mul_comm ..)
  · rw [← X.mean_eq]
    exact (mass_second_hasSum hd hX).congr_fun (fun k => mul_comm ..)
  · rw [← X.mean_eq]
    exact endpoint_sum hd hX H.left.admissible H.admissible

theorem population_rate (H : Partners X Y δ T) (R : ℝ) :
    uniformRate δ T R ≤ lowerRate (mass X.η) (crossR X.η X.triple Y.triple)
      (coefficient X Y) R := by
  have hd := H.left.pos
  have ht := zero_lt_one.trans_le H.left.big
  have hc := coefficient_pos H
  have hm := coefficientMin_pos hd ht
  have hv := coefficientMax_pos hd ht
  have hw := (sq_nonneg _).trans (degree_one H)
  have hh := cosh_pos R
  have hb : 1+4/coefficient X Y ≤ 1+4/coefficientMin δ T :=
    add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hm (coefficient_bounds H).1)
  unfold uniformRate lowerRate
  exact div_le_div₀ (by positivity) (div_le_div₀ (by positivity)
    (div_le_div_of_nonneg_right (degree_one H) (sq_nonneg _)) (by positivity)
    (pow_le_pow_left₀ (by positivity) hb 2)) (by positivity)
    (add_le_add (coefficient_bounds H).2 le_rfl)

theorem population_square (H : Partners X Y δ T) (hh : 0 ≤ h) (hb : 0 ≤ b) :
    P (mass X.η) (crossR X.η X.triple Y.triple) X.D (X.τ*Y.τ) (coefficient X Y) h b ≤
      -(coefficient X Y/2) * (b-mu (mass X.η) (crossR X.η X.triple Y.triple)
        (coefficient X Y) h)^2 := by
  have hm := population_moments H
  exact (population_law H).max_square hm.rho hm.mean_pos hm.mixed hm.first hm.second
    hm.endpoint hm.subcritical hm.coefficient hh hb

/-- Uniform control along the whole integration interval in Step 6. -/
theorem population_derivative (H : Partners X Y δ T) (hh : 0 ≤ h) (hR : h ≤ R) :
    let w := mass X.η
    let c := crossR X.η X.triple Y.triple
    let a := coefficient X Y
    HasDerivWithinAt (mu w c a) (muSlope w c a h) (Set.Ici 0) h ∧
    uniformRate δ T R ≤ muSlope w c a h ∧ uniformRate δ T R * h ≤ mu w c a h := by
  have ha := population_law H
  have hr := population_rate H R
  exact ⟨ha.mu_deriv hh,hr.trans (ha.muSlope_lower hh hR),
    (mul_le_mul_of_nonneg_right hr hh).trans (ha.mu_lower hh hR)⟩

theorem population_upper (H : Partners X Y δ T) (hh : 0 ≤ h) :
    mu (mass X.η) (crossR X.η X.triple Y.triple) (coefficient X Y) h ≤
      (T*2/coefficientMin δ T) * h := by
  have ha := population_law H
  have hu := ha.mu_upper hh
  rw [(population_moments H).first.tsum_eq] at hu
  have ht := zero_lt_one.trans_le H.left.big
  exact hu.trans (mul_le_mul_of_nonneg_right (div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_right H.left.degree_hi (by norm_num)) (coefficientMin_pos H.left.pos ht)
    (coefficient_bounds H).1) hh)

end GraphClustering.Pressure.Original
end
