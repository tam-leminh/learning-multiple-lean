module

public import SearchLimitTimes
public import ReflectionPeak

/-! Pathwise convergence of maxima on moving intervals of the Gaussian grid. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {i j J : ℕ} {x y : ℕ → ℝ} {u : ℝ}


def maximum (i j : ℕ) (x : ℕ → ℝ) : ℝ :=
  if h : i ≤ j then (Icc i j).sup' (nonempty_Icc.mpr h) x else 0

theorem maximum_eq (h : i ≤ j) (x : ℕ → ℝ) :
    maximum i j x = (Icc i j).sup' (nonempty_Icc.mpr h) x := dite_eq_left h

theorem maximum_meas (i j : ℕ) : Measurable (maximum i j) := by
  by_cases h : i ≤ j
  · have he : maximum i j = (Icc i j).sup' (nonempty_Icc.mpr h)
        (fun n => fun x : ℕ → ℝ => x n) := by
      ext
      rw [maximum_eq h, Finset.sup'_apply]
    rw [he]
    exact measurable_sup' _ fun _ _ => measurable_pi_apply _
  · unfold maximum
    simp only [dite_eq_right h]
    exact measurable_const

theorem maximum_congr (h : ∀ k ∈ Icc i j, x k = y k) :
    maximum i j x = maximum i j y := by
  unfold maximum
  split
  · exact sup'_congr _ rfl h
  · rfl

theorem maximum_mul (i j : ℕ) (x : ℕ → ℝ) (hu : 0 ≤ u) :
    maximum i j (fun k => u * x k) = u * maximum i j x := by
  unfold maximum
  split
  · rw [mul_comm u _, Finset.sup'_mul₀ hu]
    exact sup'_congr _ rfl fun _ _ => mul_comm _ _
  · rw [mul_zero]

theorem maximum_close (hu : 0 ≤ u) (h : ∀ k ∈ Icc i j, |x k - y k| ≤ u) :
    |maximum i j x - maximum i j y| ≤ u := by
  by_cases hij : i ≤ j
  · obtain ⟨a, ha, hx⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hij) x
    obtain ⟨b, hb, hy⟩ := exists_mem_eq_sup' (nonempty_Icc.mpr hij) y
    rw [maximum_eq hij, maximum_eq hij]
    have hl := (abs_le.mp (h b hb)).1
    have hr := (abs_le.mp (h a ha)).2
    rw [abs_le]
    constructor <;> linarith only [le_sup' x hb, le_sup' y ha, hx, hy, hl, hr]
  · simpa only [maximum, dite_eq_right hij, sub_zero, abs_zero] using hu

variable {m : ℕ} {T : ℕ → ℝ} {s t : ℝ≥0} {a b : ℕ → ℕ} {f : ℝ≥0 → ℝ}


theorem nearby (hf : Continuous f) {v : ℝ≥0} {r : ℝ} (hv : f v < r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w, dist w v < δ → f w < r := by
  obtain ⟨δ,hδ,h⟩ := Metric.continuous_iff.mp hf v (r - f v) (sub_pos.mpr hv)
  refine ⟨δ,hδ,fun w hw => ?_⟩
  have hh := h _ hw
  rw [Real.dist_eq,abs_lt] at hh
  linarith [hh.2]

theorem maximum_limit (hT : Tendsto T atTop atTop) (hm : 0 < m)
    (ha : AtScale T a s) (hb : AtScale T b t) (hst : s < t) (hf : Continuous f) :
    Tendsto (fun n => maximum (a n) (b n) (fun j => f (scaled m (T n) j)))
      atTop (𝓝 (Reflection.maximum f s t)) := by
  have hc := Reflection.maximum_spec hst.le hf.continuousOn
  have hab := ha.lt hb hT (NNReal.coe_lt_coe.mpr hst)
  apply tendsto_order.mpr
  constructor
  · intro r hr
    obtain ⟨v,hv,hv'⟩ := hc.1
    obtain ⟨j,hj,hj'⟩ := approximate hT hm ha hb hst hv
    rw [← hv'] at hr
    filter_upwards [hab,hj,((hf.tendsto v).comp hj').eventually_const_lt hr] with n hn hjn hh
    rw [maximum_eq hn.le]
    exact hh.trans_le (Finset.le_sup' (fun i => f (scaled m (T n) i)) hjn)
  · intro r hr
    obtain ⟨δ,hδ,h⟩ := nearby hf ((hc.2 ⟨s,⟨le_rfl,hst.le⟩,rfl⟩).trans_lt hr)
    obtain ⟨ε,hε,h'⟩ := nearby hf ((hc.2 ⟨t,⟨hst.le,le_rfl⟩,rfl⟩).trans_lt hr)
    filter_upwards [hab, Metric.tendsto_nhds.mp (ha.scaled_limit hT hm) δ hδ,
        Metric.tendsto_nhds.mp (hb.scaled_limit hT hm) ε hε] with n hn hl hu
    rw [maximum_eq hn.le, Finset.sup'_lt_iff]
    intro i hi
    obtain ⟨hi,hj⟩ := Finset.mem_Icc.mp hi
    rcases le_total (scaled m (T n) i) s with h₁|h₁
    · apply h
      rw [NNReal.dist_eq, abs_lt] at hl ⊢
      have hv := NNReal.coe_le_coe.mpr (scaled_mono m (T n) hi)
      have hw := NNReal.coe_le_coe.mpr h₁
      constructor <;> linarith
    rcases le_total (scaled m (T n) i) t with h₂|h₂
    · exact (hc.2 ⟨_,⟨h₁,h₂⟩,rfl⟩).trans_lt hr
    · apply h'
      rw [NNReal.dist_eq, abs_lt] at hu ⊢
      have hv := NNReal.coe_le_coe.mpr (scaled_mono m (T n) hj)
      have hw := NNReal.coe_le_coe.mpr h₂
      constructor <;> linarith

end GraphClustering.SearchLimit
end
