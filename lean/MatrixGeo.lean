module

public import ThreeGroups

/-! Geometry of the three-group variance vectors in Proposition 6. -/

@[expose] public section
noncomputable section
open Finset Real GraphClustering.Three
open scoped Classical
namespace GraphClustering.MatrixGeo

def dimension (known : Bool) : ℕ := if known then 1 else 2

def Admissible (known : Bool) (v : ℝ) (θ : Law) : Prop := known = true → θ.ν = v

theorem mag_nonneg (q : Triple) : 0 ≤ mag q := Real.sqrt_nonneg _

theorem mag_le {q : Triple} {C : ℝ} (h : ∀ i, |q i| ≤ C) : mag q ≤ C := by
  refine (sq_le_sq₀ (mag_nonneg _) ((abs_nonneg _).trans (h 0))).mp ?_
  rw [mag_sq, dot_sq, Fin.sum_univ_three]
  have hh (i : GroupIndex) : q i ^ 2 ≤ C ^ 2 :=
    sq_le_sq.mpr ((h i).trans (le_abs_self _))
  linarith [hh 0, hh 1, hh 2]

theorem coordinate_le (q : Triple) (i : GroupIndex) : |q i| ≤ 2 * mag q := by
  have hm := mag_nonneg q
  have h := single_le_sum (s := univ) (f := fun k => q k ^ 2)
    (fun k _ => sq_nonneg _) (mem_univ i)
  have he := mag_sq q
  rw [dot_sq] at he
  refine (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * mag q)).mp ?_
  rw [sq_abs]
  nlinarith

theorem mag_upper (a : Law) : mag a.q ≤ √2 := by
  refine (sq_le_sq₀ (mag_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [mag_sq, dot_sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have h : ∑ i, a.q i ^ 2 ≤ ∑ i, 2 * a.q i := by
    refine sum_le_sum fun i _ => ?_
    nlinarith [a.lower i, a.upper i]
  rw [← mul_sum, a.mean] at h
  linarith

theorem strength_lower (a : Law) : 1 / √2 ≤ a.ν := by
  rw [div_le_iff₀ (by positivity)]
  exact a.calibration.symm.le.trans (mul_le_mul_of_nonneg_left (mag_upper a) a.positive.le)

theorem strength_half (a : Law) : 1 / 2 ≤ a.ν := by
  refine le_trans ?_ (strength_lower a)
  exact one_div_le_one_div_of_le (by positivity) (by norm_num)

theorem gap_nonneg (a b : Law) : 0 ≤ gap a b := mag_nonneg _

theorem gap_symm (a b : Law) : gap a b = gap b a := by
  apply (sq_eq_sq₀ (gap_nonneg _ _) (gap_nonneg _ _)).mp
  simp only [gap, mag_sq, dot_sq, Pi.sub_apply]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem strength_profile (a b : Law) : |a.ν - b.ν| ≤ 2 * gap a b := by
  have hs (x : Law) : ∑ i, x.f i = x.ν * 3 := by
    simp only [Law.f, ← mul_sum, x.mean]
  have h : |∑ i, (a.f - b.f) i| ≤ ∑ _i : GroupIndex, 2 * gap a b :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => coordinate_le _ _)
  simp only [Pi.sub_apply, sum_sub_distrib, hs, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← sub_mul, abs_mul] at h
  norm_num at h
  linarith

theorem q_profile (a b : Law) (i : GroupIndex) :
    |a.q i - b.q i| ≤ 12 * gap a b := by
  have he : a.ν * (a.q i - b.q i) = (a.f - b.f) i - (a.ν - b.ν) * b.q i := by
    simp only [Pi.sub_apply, Law.f]
    ring
  have h := calc
    1 / 2 * |a.q i - b.q i| ≤ a.ν * |a.q i - b.q i| :=
      mul_le_mul_of_nonneg_right (strength_half a) (abs_nonneg _)
    _ = |(a.f - b.f) i - (a.ν - b.ν) * b.q i| := by
      rw [← he, abs_mul, abs_of_pos a.positive]
    _ ≤ |(a.f - b.f) i| + |(a.ν - b.ν) * b.q i| := abs_sub _ _
    _ ≤ 2 * gap a b + 2 * gap a b * 2 := by
      rw [abs_mul, abs_of_nonneg (b.lower i)]
      exact add_le_add (coordinate_le _ _) (mul_le_mul (strength_profile a b) (b.upper i)
        (b.lower i) (by linarith [gap_nonneg a b]))
  linarith

theorem inverse_lipschitz (a b : Law) : mag (a.q - b.q) ≤ 12 * gap a b :=
  mag_le (q_profile a b)

theorem target_lipschitz (a b : Law) :
    |a.target - b.target| ≤ 24 * gap a b := by
  have he : a.target - b.target = (a.q 0 - b.q 0) - (a.q 1 - b.q 1) := by
    unfold Law.target
    ring
  rw [he]
  exact (abs_sub _ _).trans (by linarith [q_profile a b 0, q_profile a b 1])

theorem profile_lipschitz (a b : Law) : gap a b ≤ mag (a.q - b.q) := by
  have h (x : Law) (i : GroupIndex) : x.q i = mag x.q * x.f i := by
    rw [Law.f, ← mul_assoc, mul_comm (mag x.q), x.calibration, one_mul]
  have he : mag (a.q - b.q)^2 =
      (mag a.q - mag b.q)^2 + mag a.q * mag b.q * gap a b ^ 2 := by
    have he' : mag (a.q - b.q)^2 = mag a.q ^ 2 + mag b.q ^ 2 - 2 * dot a.q b.q := by
      rw [mag_sq, mag_sq, mag_sq, dot_sq, dot_sq, dot_sq]
      simp only [Pi.sub_apply, sub_sq, sum_add_distrib, sum_sub_distrib, mul_assoc,
        ← mul_sum, dot]
      ring
    have hd : dot a.q b.q = mag a.q * mag b.q * dot a.f b.f := by
      unfold dot
      rw [← mul_div_assoc, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [h a i, h b i]
      ring
    rw [he', hd, dot_gap]
    ring
  refine (sq_le_sq₀ (gap_nonneg _ _) (mag_nonneg _)).mp ?_
  rw [he]
  exact le_add_of_nonneg_of_le (sq_nonneg _) (le_mul_of_one_le_left
    (sq_nonneg _) (one_le_mul_of_one_le_of_one_le (mag_lower a) (mag_lower b)))

/-- Orthogonal coordinates in the mean-one plane, both scaled by √6. -/
def vertical (a : Law) : ℝ := √3 * (1 - a.q 2)

theorem vertical_lipschitz (a b : Law) :
    |vertical a - vertical b| ≤ 24 * gap a b := by
  unfold vertical
  rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_of_nonneg (sqrt_nonneg _), abs_sub_comm]
  have h := mul_le_mul (show √(3:ℝ) ≤ 2 by norm_num [Real.sqrt_le_iff]) (q_profile a b 2)
    (abs_nonneg _) (by norm_num)
  linarith

theorem plane_radius (a : Law) :
    a.target ^ 2 + vertical a ^ 2 = 6 * (mag a.q ^ 2 - 1) := by
  have h : a.q 2 = 3 - a.q 0 - a.q 1 := by
    have hh := a.mean
    rw [Fin.sum_univ_three] at hh
    linarith
  rw [Law.target, vertical, mul_pow, Real.sq_sqrt (by norm_num), mag_sq, dot_sq,
    Fin.sum_univ_three, h]
  ring

theorem plane_distance (a b : Law) :
    (a.target - b.target)^2 + (vertical a - vertical b)^2 =
      6 * mag (a.q - b.q)^2 := by
  have h (x : Law) : x.q 2 = 3 - x.q 0 - x.q 1 := by
    have hh := x.mean
    rw [Fin.sum_univ_three] at hh
    linarith
  rw [Law.target, Law.target, vertical, vertical, ← mul_sub, mul_pow,
    Real.sq_sqrt (by norm_num), mag_sq, dot_sq, Fin.sum_univ_three]
  simp only [Pi.sub_apply, h]
  ring

theorem circle {a b : Law} (h : a.ν = b.ν) :
    a.target ^ 2 + vertical a ^ 2 = b.target ^ 2 + vertical b ^ 2 := by
  have he : mag a.q = mag b.q := by
    apply mul_left_cancel₀ a.positive.ne'
    rw [a.calibration, h, b.calibration]
  rw [plane_radius, plane_radius, he]

theorem dot_variance_lower (a b : Law) : 1 / 3 ≤ dot a.q b.q := by
  have hor (i j k : GroupIndex)
      (h : ∀ x : Triple, ∑ t, x t = x i + x j + x k)
      (hij : a.q i ≤ a.q j) (hjk : a.q j ≤ a.q k) : 1 / 3 ≤ dot a.q b.q := by
    have ha := (h a.q).symm.trans a.mean
    have hb := (h b.q).symm.trans b.mean
    unfold dot
    rw [h]
    have hh : a.q i * b.q i + a.q j * b.q j + a.q k * b.q k =
        2 * a.q i + a.q j + (a.q j - a.q i) * (2 - b.q i) +
        (a.q k - a.q j) * b.q k := by
      linear_combination a.q j * hb
    rw [hh]
    linarith [a.lower i, a.upper k,
      mul_nonneg (sub_nonneg.mpr hij) (sub_nonneg.mpr (b.upper i)),
      mul_nonneg (sub_nonneg.mpr hjk) (b.lower k)]
  rcases le_total (a.q 0) (a.q 1) with h | h
  · rcases le_total (a.q 1) (a.q 2) with e | e
    · exact hor 0 1 2 (fun _ => Fin.sum_univ_three _) h e
    rcases le_total (a.q 0) (a.q 2) with g | g
    · exact hor 0 2 1 (by intro x; rw [Fin.sum_univ_three]; ring) g e
    · exact hor 2 0 1 (by intro x; rw [Fin.sum_univ_three]; ring) g h
  · rcases le_total (a.q 0) (a.q 2) with e | e
    · exact hor 1 0 2 (by intro x; rw [Fin.sum_univ_three]; ring) h e
    rcases le_total (a.q 1) (a.q 2) with g | g
    · exact hor 1 2 0 (by intro x; rw [Fin.sum_univ_three]; ring) g e
    · exact hor 2 1 0 (by intro x; rw [Fin.sum_univ_three]; ring) g h

theorem dot_lower (a b : Law) : 1 / 6 ≤ dot a.f b.f := by
  have h : dot a.f b.f = a.ν * b.ν * dot a.q b.q := by
    unfold dot
    rw [← mul_div_assoc, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by unfold Law.f; ring
  have hh := mul_le_mul (strength_lower a) (strength_lower b) (by positivity) a.positive.le
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num)] at hh
  rw [h]
  have ht := mul_le_mul hh (dot_variance_lower a b) (by norm_num)
    (mul_nonneg a.positive.le b.positive.le)
  linarith

end GraphClustering.MatrixGeo
end
