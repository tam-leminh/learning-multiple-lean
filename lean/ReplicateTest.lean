module

public import ReplicateRegular

/-! Residual testing at a fixed starting direction, on the same Gaussian matrices as the scores. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {b B r R : ℝ} {t : Design b B} {H : Op n} {a : Spike n p}
variable {w : E p}

def start (hw : w ≠ 0) : Start p :=
  ⟨Measure.dirac (direction w),inferInstance,by
    rw [ae_dirac_eq]
    exact Angular.unit hw⟩

theorem aligned (hw : w ≠ 0) (ha : Angle a.t (direction w) r) :
    Aligned (start hw) a.t r := by
  unfold Aligned start
  simp only [ae_dirac_eq]
  exact ha

theorem start_law (hw : w ≠ 0) (i : Fin m) :
    MeasurePreserving (fun Z : ArrayData m n p => (direction w,matrix (Z i)))
      (standard m n p) (sample n (start hw)) := by
  have h : MeasurePreserving (fun Y : Data n p => (direction w,matrix Y))
      (stdGaussian (Data n p)) (sample n (start hw)) := by
    refine ⟨measurable_const.prodMk matrix_continuous.measurable,?_⟩
    change _ = (Measure.dirac (direction w)).prod (Probe.noise (Fin n) (Fin p))
    rw [Measure.dirac_prod,Probe.noise,Measure.map_map
      (show Measurable (Prod.mk (direction w) : Rect n p → E p × Rect n p)
        from measurable_const.prodMk measurable_id) matrix_continuous.measurable]
    rfl
  exact h.comp (measurePreserving_eval (fun _ => stdGaussian (Data n p)) i)

theorem null_at (ht : TestGuarantee t) (hs : Side n p b) (hH : WeightOK H)
    (hw : w ≠ 0) (hr : (n:ℝ)^(-(1/3:ℝ)) ≤ r) (hu : r ≤ t.topScale) (i : Fin m) :
    standard m n p {Z | t.reject r H (direction w) (matrix (Z i))} ≤ t.total n r := by
  have hm : MeasurableSet {z : E p × Rect n p | t.reject r H z.1 z.2} :=
    t.observable measurable_const measurable_fst measurable_snd _
  have he := (start_law (n := n) hw i).measure_preimage hm.nullMeasurableSet
  exact he.le.trans (ht.null (start hw) hs hH.symm
    (hH.second hs.hn t.tune.opos.le ((by positivity : 0 ≤ (n:ℝ)^(-(1/3:ℝ))).trans hr)) hr hu)

theorem miss_at (ht : TestGuarantee t) (hs : Side n p b) (h : Regular b H a)
    (hw : w ≠ 0) (hr : (n:ℝ)^(-(1/3:ℝ)) ≤ r) (hu : r ≤ t.topScale)
    (ha : Angle a.t (direction w) r) (h1 : |a.rate H-1| ≤ 1)
    (hB : |a.rate H-1| ≤ B*r) (i : Fin m) :
    standard m n p {Z | ¬t.reject r H (direction w) (matrix (Z i + data a))} ≤ t.total n r := by
  have hm : MeasurableSet {z : E p × Rect n p | ¬t.reject r H z.1 (z.2 + a.mat)} :=
    (t.observable measurable_const measurable_fst
      (show Measurable (fun z : E p × Rect n p => z.2 + a.mat) from
        measurable_snd.add measurable_const) r).compl
  have he := (start_law (n := n) hw i).measure_preimage hm.nullMeasurableSet
  have hp := ht.power (start hw) (h.inputs hs t.tune.opos.le
      ((by positivity : 0 ≤ (n:ℝ)^(-(1/3:ℝ))).trans hr) h1)
    hB (aligned hw ha) hr hu
  simp only [matrix_add,data_matrix]
  exact he.le.trans (le_add_self.trans hp)

def top (t : Design b B) := min t.topScale 1

theorem top_pos (t : Design b B) : 0 < top t := lt_min t.top_pos zero_lt_one

def scale (R : ℝ) (i : ℕ) := (2:ℝ)^i*R

theorem scale_lower (hR : 0 ≤ R) (i : ℕ) : R ≤ scale R i :=
  le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))

theorem scale_lt (hr : 0 < R) (hn : 1 ≤ n*R) {i : ℕ} (hi : scale R i ≤ 1) :
    i < n := by
  have h : (2:ℝ)^i ≤ n := le_of_mul_le_mul_right (hi.trans hn) hr
  exact Nat.lt_two_pow_self.trans_le (by exact_mod_cast h)

theorem choose_scale (hr : 0 < R) (hn : 1 ≤ n*R) {z : ℝ}
    (hl : R ≤ z) (hu : z ≤ top t) :
    ∃ i : Fin n, scale R i ≤ z ∧ z < 2 * scale R i := by
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near ((one_le_div hr).mpr hl)
    (by norm_num : (1:ℝ) < 2)
  have he : scale R i ≤ z := (le_div_iff₀ hr).mp hi
  refine ⟨⟨i,scale_lt hr hn (he.trans (hu.trans (min_le_right _ _)))⟩,he,?_⟩
  rw [div_lt_iff₀ hr,pow_succ] at hi'
  change z < 2*((2:ℝ)^i*R)
  linarith


end GraphClustering.Replicate
end
