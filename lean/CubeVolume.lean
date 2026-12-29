module

public import ProfileResult
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Uniform cube measure and the joint small-ball and strip estimate used in (49). -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {I : Type*} [Fintype I]

def box (x r : I → ℝ) : Set (I → ℝ) := Set.Icc (x - r) (x + r)
def cube (x : I → ℝ) (r : ℝ) := box x (fun _ => r)
def uniform (x : I → ℝ) (r : ℝ) : Measure (I → ℝ) :=
  (volume (cube x r))⁻¹ • volume.restrict (cube x r)

omit [Fintype I] in
theorem mem_box {x y r : I → ℝ} : y ∈ box x r ↔ ∀ i, |y i - x i| ≤ r i := by
  constructor
  · intro hy i
    have a : x i - r i ≤ y i := hy.1 i
    have b : y i ≤ x i + r i := hy.2 i
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h
    constructor
    · intro i
      change x i - r i ≤ y i
      linarith [(abs_le.mp (h i)).1]
    · intro i
      change y i ≤ x i + r i
      linarith [(abs_le.mp (h i)).2]

theorem volume_box (x r : I → ℝ) (hr : ∀ i, 0 ≤ r i) :
    volume.real (box x r) = ∏ i, 2 * r i := by
  rw [measureReal_def, box, Real.volume_Icc_pi_toReal]
  · refine prod_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  · intro i
    simp only [Pi.add_apply, Pi.sub_apply]
    linarith [hr i]

theorem volume_cube (x : I → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (cube x r) = (2*r)^Fintype.card I := by
  simp only [cube, volume_box _ _ (fun _ => hr), prod_const, card_univ]

theorem uniform_prob (x : I → ℝ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (uniform x r) := by
  have hpos : 0 < (volume (cube x r)).toReal := by
    rw [← measureReal_def, volume_cube x hr.le]
    positivity
  obtain ⟨h₁,h₂⟩ := ENNReal.toReal_pos_iff.mp hpos
  constructor
  rw [uniform, smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h₁.ne' h₂.ne]

theorem uniform_box_bound {x : I → ℝ} {r : ℝ} (hr : 0 < r)
    (y u : I → ℝ) (hu : ∀ i, 0 ≤ u i) (S : Set (I → ℝ))
    (hs : S ∩ cube x r ⊆ box y u) :
    (uniform x r).real S ≤ ((2*r)^Fintype.card I)⁻¹ * ∏ i, 2 * u i := by
  rw [← volume_box y u hu, ← volume_cube x hr.le, measureReal_def, uniform, smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.restrict_apply'
      (show MeasurableSet (cube x r) from measurableSet_Icc)]
  exact mul_le_mul_of_nonneg_left (measureReal_mono hs
    (isCompact_Icc.measure_lt_top.ne)) (by positivity)

/-- The centre is two half-widths below zero in the covariance coordinate. -/
theorem negative_cube (i : I) {p : (I → ℝ) → Prop} (hp : ∀ᶠ y in 𝓝 0, p y) :
    ∃ x : I → ℝ, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ cube x r, y i < 0 ∧ p y := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hp
  refine ⟨fun _ => -δ/2, δ/4, by positivity, fun y hy => ?_⟩
  have hh (j : I) : |y j - -δ/2| ≤ δ/4 := mem_box.mp hy j
  refine ⟨by linarith [(abs_le.mp (hh i)).2], hs ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg
    (show 0 ≤ 3*δ/4 by positivity)).mpr ?_) (by linarith)
  intro j
  rw [Real.norm_eq_abs, abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (hh j)
  constructor <;> linarith

/-- Uniform bound for a subset of a ball with one thin coordinate.
The set need not be measurable. -/
theorem uniform_strip {x : I → ℝ} {r K : ℝ} (hr : 0 < r) (hK : 1 ≤ K)
    (i : I) {y : I → ℝ} {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (S : Set (I → ℝ)) (hs : ∀ z ∈ S ∩ cube x r,
      dist z y ≤ K*t ∧ |z i - y i| ≤ ε) :
    (uniform x r).real S ≤ (K/r)^Fintype.card I * t^Fintype.card I * min 1 (ε/t) := by
  let u := fun j => if j = i then K*t*min 1 (ε/t) else K*t
  have hu (j) : 0 ≤ u j := by unfold u; split <;> positivity
  have hz : S ∩ cube x r ⊆ box y u := by
    intro z h
    obtain ⟨hd,hz⟩ := hs z h
    apply mem_box.mpr
    intro j
    have hj : |z j - y j| ≤ K*t := by
      rw [← Real.dist_eq]
      exact (dist_le_pi_dist z y j).trans hd
    unfold u
    split
    · subst j
      rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ K*t), mul_one,
        mul_assoc, mul_div_cancel₀ _ ht.ne']
      exact le_min hj (hz.trans (le_mul_of_one_le_left hε.le hK))
    · exact hj
  have hprod : (∏ j, 2 * u j) = (2*(K*t))^Fintype.card I * min 1 (ε/t) := by
    calc
      _ = ∏ j : I, (2*(K*t)) * (if i = j then min 1 (ε/t) else 1) := by
        refine prod_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · subst j; simp [u,mul_assoc]
        · simp [u,hij,Ne.symm hij]
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, prod_ite_eq]; simp
  refine (uniform_box_bound hr y u hu S hz).trans_eq ?_
  rw [hprod, ← mul_assoc, ← inv_pow, ← mul_pow, ← mul_pow]
  congr 2
  field_simp

end GraphClustering.Cube
end
