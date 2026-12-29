module

public import SearchLimitMax
public import SearchLimitBrownian
public import Lemma10

/-! Finite grids and convergence of the normalized maximum and maximum difference. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {m J l r : ℕ} {T : ℕ → ℝ} {t u α b : ℝ}
variable {x y : ℕ → ℝ}


abbrev Vector (J : ℕ) := Fin (J+1) → ℝ

def pad (x : Vector J) (j : ℕ) := x ⟨min j J, Nat.lt_succ_of_le (min_le_right j J)⟩

theorem pad_meas (J : ℕ) : Measurable (@pad J) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem pad_eq (f : ℕ → ℝ) {i : ℕ} (hi : i ≤ J) :
    pad (J := J) (fun j => f j) i = f i := congrArg f (min_eq_left hi)

def pathLaw (m J : ℕ) : Measure (Vector J) := grid (fun i => time m i)

instance pathLaw_prob (m J : ℕ) : IsProbabilityMeasure (pathLaw m J) := by
  unfold pathLaw
  infer_instance

def draw (m J : ℕ) (t : ℝ) (ω : ℝ≥0 → ℝ) : Vector J :=
  fun i => √(m*t) * W (scaled m t i) ω

theorem draw_law (hm : 0 < m) (ht : 0 < t) (J : ℕ) :
    HasLaw (draw m J t) (pathLaw m J) law := by
  have hu : 0 < (m*t).toNNReal := toNNReal_pos.mpr (by positivity)
  have hb := brownian.smul (inv_ne_zero hu.ne')
  refine (brownian_grid hb.toIsPreBrownianReal (fun i : Fin (J+1) => time m i)).congr ?_
  filter_upwards with ω
  ext i
  rw [draw,scaled,div_eq_mul_inv,mul_comm (time m _), NNReal.coe_inv, sqrt_inv, inv_inv,
    Real.coe_toNNReal _ (by positivity)]

def gap (l r J : ℕ) (x : ℕ → ℝ) := maximum 0 l x - maximum r J x

theorem gap_meas (l r J : ℕ) : Measurable (gap l r J) :=
  (maximum_meas 0 l).sub (maximum_meas r J)

structure Statistic (J : ℕ) (F : (ℕ → ℝ) → ℝ) : Prop where
  homogeneous : ∀ x u, 0 ≤ u → F (fun i => u * x i) = u * F x
  close : ∀ x y u, 0 ≤ u → (∀ i ≤ J, |x i - y i| ≤ u) → |F x - F y| ≤ 2 * u

theorem stat_max (hl : l ≤ J) : Statistic J (maximum 0 l) := by
  refine ⟨fun x _ hu => maximum_mul _ _ x hu, fun x y u hu hxy => ?_⟩
  refine (maximum_close hu ?_).trans (by linarith : u ≤ 2 * u)
  exact fun i hi => hxy i ((mem_Icc.mp hi).2.trans hl)

theorem stat_gap (hl : l ≤ J) (r : ℕ) : Statistic J (gap l r J) := by
  constructor
  · intro x u hu
    rw [gap,gap,maximum_mul _ _ _ hu,maximum_mul _ _ _ hu,mul_sub]
  · intro x y u hu hxy
    have hh : |maximum 0 l x - maximum 0 l y| ≤ u :=
      maximum_close hu fun i hi => hxy i ((mem_Icc.mp hi).2.trans hl)
    have hh' : |maximum r J x - maximum r J y| ≤ u :=
      maximum_close hu fun i hi => hxy i (mem_Icc.mp hi).2
    rw [gap,gap,abs_le]
    constructor <;> linarith [abs_le.mp hh, abs_le.mp hh']

theorem Statistic.draw_eq {F : (ℕ → ℝ) → ℝ} (h : Statistic J F)
    (m : ℕ) (t : ℝ) (ω : ℝ≥0 → ℝ) :
    F (pad (draw m J t ω)) = √(m*t) * F (fun j => W (scaled m t j) ω) := by
  rw [← h.homogeneous _ _ (sqrt_nonneg _)]
  refine sub_eq_zero.mp (abs_nonpos_iff.mp ?_)
  simpa only [mul_zero] using h.close (pad (draw m J t ω))
    (fun j => √(m*t) * W (scaled m t j) ω) 0 le_rfl (fun i hi => by
      simp [pad,draw,min_eq_left hi])

variable {L R H : ℕ → ℕ} {F : ℕ → (ℕ → ℝ) → ℝ} {Y : (ℝ≥0 → ℝ) → ℝ}
variable {e : ℕ → ℝ}


structure Limit (m : ℕ) (T : ℕ → ℝ) (H : ℕ → ℕ) (F : ℕ → (ℕ → ℝ) → ℝ)
    (Y : (ℝ≥0 → ℝ) → ℝ) : Prop where
  meas : ∀ n, Measurable (F n)
  stat : ∀ᶠ n in atTop, Statistic (H n) (F n)
  limit : ∀ᵐ ω ∂law,
    Tendsto (fun n => F n (fun i => W (scaled m (T n) i) ω)) atTop (𝓝 (Y ω))
  measurable : AEMeasurable Y law
  atom : ∀ b, law {ω | Y ω = b} = 0

def tail (Y : (ℝ≥0 → ℝ) → ℝ) (b : ℝ) := law.real {ω | b < Y ω}

theorem Limit.grid_tail (h : Limit m T H F Y) (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (he : Tendsto (fun n => e n / √(m * T n)) atTop (𝓝 b)) :
    Tendsto (fun n => (pathLaw m (H n)).real {x | e n < F n (pad x)})
      atTop (𝓝 (tail Y b)) := by
  let A n := {ω | e n / √(m * T n) < F n (fun i => W (scaled m (T n) i) ω)}
  have hm' (n : ℕ) : NullMeasurableSet (A n) law :=
    nullMeasurableSet_lt aemeasurable_const
      ((h.meas n).comp_aemeasurable (AEMeasurable.of_eval fun i => brownian.aemeasurable (scaled m (T n) i)))
  have hne : ∀ᵐ ω ∂law, Y ω ≠ b := measure_eq_zero_iff_ae_notMem.mp (h.atom b)
  have hh := Reflection.measure_limit (A := A) (B := {ω | b < Y ω}) hm'
    (nullMeasurableSet_lt aemeasurable_const h.measurable) ?_
  · refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hh).congr' ?_
    filter_upwards [hT.eventually (eventually_gt_atTop 0), h.stat] with n hn hs
    have hu := (draw_law hm hn (H n)).measureReal_eq (p := fun x => e n < F n (pad x))
      (measurableSet_lt measurable_const ((h.meas n).comp (pad_meas _)))
    rw [← hu]
    change law.real (A n) = _
    congr 1
    ext ω
    simp only [A, Set.mem_ofPred_eq, hs.draw_eq]
    rw [div_lt_iff₀ (by positivity : 0 < √(m * T n)), mul_comm]
  filter_upwards [hne, h.limit] with ω hn hl
  rcases lt_or_gt_of_ne hn with hlt|hgt
  · filter_upwards [hl.eventually_lt he hlt] with n hh using iff_of_false hh.not_gt hlt.not_gt
  · filter_upwards [he.eventually_lt hl hgt] with n hh using iff_of_true hh hgt

def margin (α : ℝ) := Reflection.difference W α.toNNReal 1

def first (α : ℝ) := Reflection.before W α.toNNReal

def chance (α : ℝ) := tail (margin α)

theorem chance_zero (hα : 0 < α) (hα' : α < 1) :
    chance α 0 = (2 / π) * arcsin √α := by
  have h := (Reflection.lemma10 brownian (toNNReal_pos.mpr hα)
    ((toNNReal_lt_iff_lt_coe hα.le).mpr hα')).2.2
  simpa only [chance,tail,margin,Reflection.difference,sub_pos,coe_toNNReal _ hα.le] using h

theorem chance_continuous (hα : 0 < α) (hα' : α < 1) : Continuous (chance α) := by
  have h := (Reflection.lemma10 brownian (toNNReal_pos.mpr hα)
    ((toNNReal_lt_iff_lt_coe hα.le).mpr hα')).1
  have hm : AEMeasurable (margin α) law := (Reflection.diff_law (T := 1) brownian (toNNReal_pos.mpr hα)
    ((toNNReal_lt_iff_lt_coe hα.le).mpr hα')).aemeasurable
  have he : chance α = fun b => 1 - law.real {ω | margin α ω ≤ b} := by
    ext b
    rw [← probReal_compl_eq_one_sub₀ (nullMeasurableSet_le hm aemeasurable_const)]
    unfold chance tail
    congr 1
    ext
    simp [margin]
  rw [he]
  exact continuous_const.sub h

theorem first_limit (hm : 0 < m) (hT : Tendsto T atTop atTop) (hα : 0 < α)
    (hl : AtScale T L α) (hl' : ∀ᶠ n in atTop, L n ≤ H n) :
    Limit m T H (fun n => maximum 0 (L n)) (first α) := by
  have hp := toNNReal_pos.mpr hα
  have hh := Reflection.brownian_max brownian hp
  refine ⟨fun _ => maximum_meas _ _, hl'.mono fun _ hn => stat_max hn, ?_, hh.aemeasurable, ?_⟩
  · have h₀ : AtScale T (fun _ => 0) ((0 : ℝ≥0) : ℝ) := start_scale T
    have h₁ : AtScale T L (α.toNNReal : ℝ) := by rwa [coe_toNNReal _ hα.le]
    exact brownian.cont.mono fun _ hc => maximum_limit hT hm h₀ h₁ hp hc
  intro b
  let _ := Reflection.folded_null hp
  exact (hh.measure_eq (p := fun x => x = b) (measurableSet_singleton b)).trans
    (measure_singleton _)

theorem gap_limit (hm : 0 < m) (hT : Tendsto T atTop atTop)
    (hα : 0 < α) (hα' : α < 1) (hl : AtScale T L α)
    (hr : AtScale T R α) (hh : AtScale T H 1) :
    Limit m T H (fun n => gap (L n) (R n) (H n)) (margin α) := by
  have hp := toNNReal_pos.mpr hα
  have hu : α.toNNReal < 1 := (toNNReal_lt_iff_lt_coe hα.le).mpr hα'
  have hl' := (hl.lt hh hT hα').mono fun _ hn => hn.le
  refine ⟨fun _ => gap_meas _ _ _, hl'.mono fun _ hn => stat_gap hn _, ?_,
    (Reflection.diff_law brownian hp hu).aemeasurable,
    (Reflection.lemma10 brownian hp hu).2.1⟩
  have h₁ : AtScale T R (α.toNNReal : ℝ) := by rwa [coe_toNNReal _ hα.le]
  have h₂ : AtScale T H ((1 : ℝ≥0) : ℝ) := hh
  filter_upwards [(first_limit hm hT hα hl hl').limit, brownian.cont] with ω hω hc
  exact hω.sub (maximum_limit hT hm h₁ h₂ hu hc)

end GraphClustering.SearchLimit
end
