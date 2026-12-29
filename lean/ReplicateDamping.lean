module

public import ReplicatePeaks

/-! Controlling the cost of large angles uniformly over all networks. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {l Δ C c R u L d z : ℝ} {y : Fin m → ℝ}
variable {b B : ℝ} {t : Design b B}
variable [NeZero m]

structure Damping (t : Design b B) (m n p : ℕ) (l C c R u L : ℝ) : Prop where
  positive : 0 < R
  short : totalGrowth l C m n p * R^2 ≤ u + 1
  medium : totalGrowth l C m n p ≤ t.rate*n*R/16
  saving : L ≤ t.rate*n*R^3/16
  high : totalGrowth l C m n p + L ≤ p * (top t)^4/4
  extra : totalGrowth l C m n p + L ≤ c*n

omit [NeZero m] in
theorem Damping.middle (h : Damping t m n p l C c R u L) (hz : R ≤ z) :
    totalGrowth l C m n p * z^2 + -t.rate*n*(z/2)^3 ≤ -L := by
  have h1 := pow_le_pow_left₀ h.positive.le hz 2
  have h2 := mul_le_mul_of_nonneg_right h.medium (sq_nonneg z)
  have h3 := mul_le_mul_of_nonneg_left hz (by
    have := t.rate_pos
    positivity : 0 ≤ t.rate*n*z^2)
  have h4 := mul_le_mul_of_nonneg_left h1 (by
    have := t.rate_pos
    have := h.positive
    positivity : 0 ≤ t.rate*n*R)
  linarith only [h.saving,h2,h3,h4]

def remainder (t : Design b B) (C L : ℝ) (m : ℕ) :=
  ENNReal.ofReal ((2*C)^m) * ENNReal.ofReal (1+t.prefactor) * ex (-L)

theorem medium_bound (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (h : Damping t m n p l C c R u L) (hy : Inside p y) (hz : R ≤ maxCos p y) :
    (∏ i, envelope l Δ C c n p (y i)) * t.total n (maxCos p y/2) ≤ remainder t C L m := by
  refine (mul_le_mul_left (product_growth hp hC hc hy le_rfl) _).trans ?_
  rw [Design.total,Design.decay,mul_mul_mul_comm,← ex_mul,remainder]
  exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal (by linarith)) _)
    (ex_mono (h.middle hz))

def cube (m p : ℕ) (R : ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc 0 (√p*R))

omit [NeZero m] in
theorem mcube (m p : ℕ) (R : ℝ) : MeasurableSet (cube m p R) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

def leading (C u : ℝ) (v : ℝ≥0∞) (m : ℕ) :=
  ENNReal.ofReal ((2*C)^m) * ex (u+1) * v

theorem peak_bound (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (h : Damping t m n p l C c R u L) (hy : Inside p y) (v : ℝ≥0∞) :
    (∏ i, envelope l Δ C c n p (y i)) * testBound t R n p v y ≤
      (cube m p R).indicator (fun _ => leading C u v m) y + remainder t C L m := by
  unfold testBound
  split
  next hz =>
    have hi : y ∈ cube m p R := fun i _ => ⟨(hy i).1,(maxCos_le hp).mp hz i⟩
    rw [Set.indicator_of_mem hi]
    refine le_trans ?_ le_self_add
    exact mul_le_mul_left ((product_growth hp hC hc hy hz).trans
      (mul_le_mul_right (ex_mono h.short) _)) _
  next hz =>
    refine le_trans ?_ le_add_self
    split
    · exact medium_bound hp hC hc h hy (le_of_not_ge hz)
    next hu =>
      rw [mul_one]
      refine (high_growth hp hC hc hy (top_pos t).le (lt_of_not_ge hu) h.high h.extra).trans ?_
      have he : 1 ≤ ENNReal.ofReal (1+t.prefactor) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right t.prefactor_pos.le)
      exact mul_le_mul_left (le_mul_of_one_le_right' he) _

omit [NeZero m] in
theorem inside_ae (m p : ℕ) : ∀ᵐ y ∂iid m (axis p), Inside p y := by
  apply ae_all_iff.mpr
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => axis p) i).ae
    (ae_restrict_mem measurableSet_Icc)

theorem axis_volume (p : ℕ) : axis p Set.univ = ENNReal.ofReal (√p) := by
  rw [axis,Measure.restrict_apply_univ,Real.volume_Icc,sub_zero]

omit [NeZero m] in
theorem cube_volume (m p : ℕ) (R : ℝ) :
    iid m (axis p) (cube m p R) ≤ ENNReal.ofReal (√p*R)^m := by
  rw [cube,iid,Measure.pi_pi,prod_const,card_univ,Fintype.card_fin]
  apply pow_le_pow_left
  exact (Measure.restrict_le_self (μ := (volume : Measure ℝ)) (s := Set.Icc 0 (√p)) (Set.Icc 0 (√p*R))).trans_eq
    (by rw [Real.volume_Icc,sub_zero])

theorem damped_integral (hp : 0 < p) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (h : Damping t m n p l C c R u L) (v : ℝ≥0∞) :
    (∫⁻ y, (∏ i, envelope l Δ C c n p (y i)) * testBound t R n p v y ∂iid m (axis p)) ≤
      leading C u v m * ENNReal.ofReal (√p*R)^m +
        remainder t C L m * ENNReal.ofReal (√p)^m := by
  refine (lintegral_mono_ae ((inside_ae m p).mono fun _ hy =>
    peak_bound (Δ := Δ) hp hC hc h hy v)).trans ?_
  rw [lintegral_add_right _ measurable_const,lintegral_indicator_const (mcube _ _ _),
    lintegral_const,iid,Measure.pi_univ]
  simp only [axis_volume,prod_const,card_univ,Fintype.card_fin]
  exact add_le_add_left (mul_le_mul_right (cube_volume _ _ _) _) _


end GraphClustering.Replicate
end
