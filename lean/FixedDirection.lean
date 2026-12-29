module

public import PairExperiment

/-! For fixed cycle orders the Gaussian direction can be truncated at a small
positive power of n. Its length and coordinates are controlled simultaneously. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open GraphClustering.Cycle GraphClustering.PairTest

namespace GraphClustering.LocalLaw

variable {K n p ℓ : ℕ} {D ν ε : ℝ}

/-- Coordinate cutoff for traces through order K. -/
def directionCut (K n : ℕ) : ℝ := (n:ℝ)^(1 / (8 * ((K:ℝ) + 1)))

def fixedDirection (K n p : ℕ) (ε : ℝ) : Set (Fin p → ℝ) :=
  {w | w ∈ directionEvent p ε ∧ ∀ i, |w i| ≤ directionCut K n}

theorem fixedDirection_measurable (K n p : ℕ) (ε : ℝ) :
    MeasurableSet (fixedDirection K n p ε) := by
  change MeasurableSet (directionEvent p ε ∩ {w : Fin p → ℝ | ∀ i, |w i| ≤ directionCut K n})
  apply (directionEvent_measurable p ε).inter
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le (by fun_prop) measurable_const

theorem directionCut_ge_one (K : ℕ) (hn : 0 < n) : 1 ≤ directionCut K n :=
  Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) (by positivity)

private theorem power_cut (K n : ℕ) :
    directionCut K n ^ (16 * (K+1)) = (n:ℝ)^2 := by
  rw [directionCut, ← Real.rpow_mul_natCast (Nat.cast_nonneg _), ← Real.rpow_two]
  congr 1
  push_cast
  field_simp
  ring

/-- A constant depending only on K, the 16(K+1)-st absolute Gaussian moment. -/
private def gaussMoment (K : ℕ) : ℝ :=
  ∫ x : ℝ, |x|^(16*(K+1)) ∂gaussianReal 0 1

private theorem gaussMoment_nonneg (K : ℕ) : 0 ≤ gaussMoment K :=
  integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _

private theorem coord_bound (K : ℕ) (hn : 0 < n) (i : Fin p) :
    (noise (Fin p)).real {w | directionCut K n < |w i|} ≤ gaussMoment K / (n:ℝ)^2 := by
  let μ := fun _ : Fin p => gaussianReal 0 1
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi : Integrable (fun x : ℝ => |x|^(16*(K+1))) (gaussianReal 0 1) := by
    have h := integrable_pow_of_mem_interior_integrableExpSet (μ := gaussianReal 0 1)
      (X := fun x : ℝ => x) (by simp) (16*(K+1))
    simpa only [Pi.abs_apply, abs_pow] using h.abs
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => pow_nonneg (abs_nonneg _) _) hi ((n:ℝ)^2)
  have hm : (noise (Fin p)).real {w | directionCut K n < |w i|} =
      (gaussianReal 0 1).real {x | directionCut K n < |x|} := by
    exact congrArg ENNReal.toReal ((measurePreserving_eval μ i).measure_preimage
      (s := {x | directionCut K n < |x|}) (by measurability))
  rw [hm, le_div_iff₀ (by positivity), mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)).trans hmark
  intro x h
  exact (power_cut K n).symm.le.trans
    (pow_le_pow_left₀ (zero_le_one.trans (directionCut_ge_one K hn)) (le_of_lt h) _)

/-- Simultaneous concentration with all p coordinates and the direction length. -/
theorem fixedDirection_failure {p : ℕ → ℕ} {D ε : ℝ} (K : ℕ) (hε : 0 < ε)
    (hd : ∀ᶠ n : ℕ in atTop, (n:ℝ) ≤ D * p n ∧ (p n:ℝ) ≤ D*n) :
    Tendsto (fun n => (noise (Fin (p n))).real (fixedDirection K n (p n) ε)ᶜ)
      atTop (𝓝 0) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
    (2*D/ε^2 + D*gaussMoment K)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hd, eventually_gt_atTop 0] with n hpn hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < p n := by
    by_contra! h
    have := hpn.1
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at this
    exact hn'.not_ge this
  have hp' : 0 < (p n:ℝ) := by exact_mod_cast hp
  let E (i : Fin (p n)) := {w : Fin (p n) → ℝ | directionCut K n < |w i|}
  have : IsProbabilityMeasure (noise (Fin (p n))) := by unfold noise; infer_instance
  have hsub : (fixedDirection K n (p n) ε)ᶜ ⊆
      (directionEvent (p n) ε)ᶜ ∪ ⋃ i ∈ Finset.univ, E i := by
    intro w hw
    by_cases hwe : w ∈ directionEvent (p n) ε
    · right
      have hw' : ¬∀ i, |w i| ≤ directionCut K n := fun ha => hw ⟨hwe,ha⟩
      obtain ⟨i, hi⟩ := not_forall.mp hw'
      exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, lt_of_not_ge hi⟩
    exact Or.inl hwe
  have hd1 : (noise (Fin (p n))).real (directionEvent (p n) ε)ᶜ ≤
      2 / ((p n:ℝ)*ε^2) := by
    simpa only [directionEvent, Set.compl_ofPred, not_le] using direction_concentration hp hε
  have hd2 : (noise (Fin (p n))).real (⋃ i ∈ Finset.univ, E i) ≤
      (p n:ℝ) * (gaussMoment K/(n:ℝ)^2) := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    exact (Finset.sum_le_sum (fun i _ => coord_bound K hn i)).trans_eq (by simp)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    ((add_le_add hd1 hd2).trans ?_))
  rw [add_mul]
  apply add_le_add
  · field_simp
    linarith only [hpn.1]
  have := gaussMoment_nonneg K
  refine (mul_le_mul_of_nonneg_right hpn.2 (by positivity : 0 ≤ gaussMoment K/(n:ℝ)^2)).trans_eq ?_
  field_simp

def shiftConstant (D ν : ℝ) : ℝ := 1 + Real.sqrt (2 * Real.sqrt D * ν)

theorem shiftConstant_ge_one (D ν : ℝ) : 1 ≤ shiftConstant D ν :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

private theorem loading_bound (v : Vertex n ℓ) (hv : ∀ i, v.2 i ≤ 2) (i : Fin n) :
    |loadingVector v i| ≤ Real.sqrt 2 / Real.sqrt n := by
  have h : |if (v.1.1 i).2 then (1:ℝ) else -1| = 1 := by split <;> norm_num
  rw [loadingVector, Path.signal, abs_mul, h, one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_div' _ (Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hv i)) (Real.sqrt_nonneg _)

/-- On the direction event, every shifted entry has the sparse-matrix
scale required for fixed-order residuals. -/
theorem fixed_shift_bound (hn : 0 < n) (hD : (n:ℝ) ≤ D*p) (hν : 0 ≤ ν)
    {v : Vertex n ℓ} (hv : ∀ i, v.2 i ≤ 2) {w : Fin p → ℝ}
    (hw : w ∈ fixedDirection K n p ε) (i : Fin n) (j : Fin p) :
    |shift (cycleScale (Fin n) (Fin p)) ν (loadingVector v) (unitDirection w) i j| ≤
      shiftConstant D ν * directionCut K n / Real.sqrt n := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hp' : 0 < (p:ℝ) := by
    by_contra! h
    rw [le_antisymm h (Nat.cast_nonneg _), mul_zero] at hD
    exact hn'.not_ge hD
  have hw' : |w j| ≤ directionCut K n := hw.2 j
  have hscale : cycleScale (Fin n) (Fin p) ≤ Real.sqrt D * p := by
    simp only [cycleScale, Fintype.card_fin]
    have hz := mul_le_mul_of_nonneg_right hD hp'.le
    rw [mul_assoc, ← sq] at hz
    exact (Real.sqrt_le_sqrt hz).trans_eq (by
      rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq hp'.le])
  have hcoeff : Real.sqrt (cycleScale (Fin n) (Fin p) * ν) * Real.sqrt 2 ≤
      shiftConstant D ν * Real.sqrt p := by
    have hs := mul_le_mul_of_nonneg_right hscale hν
    calc
      _ ≤ Real.sqrt (Real.sqrt D * p * ν) * Real.sqrt 2 :=
        mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (by positivity)
      _ = Real.sqrt (2 * Real.sqrt D * ν) * Real.sqrt p := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) (by positivity)
  simp only [shift, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    unitDirection, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div]
  have hcut : 0 ≤ directionCut K n := (abs_nonneg _).trans hw'
  calc
    _ ≤ Real.sqrt (cycleScale (Fin n) (Fin p) * ν) *
        (Real.sqrt 2 / Real.sqrt n * (directionCut K n / Real.sqrt p)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (loading_bound v hv i)
        (div_le_div_of_nonneg_right hw' (by positivity)) (by positivity) (by positivity))
        (by positivity)
    _ = (Real.sqrt (cycleScale (Fin n) (Fin p) * ν) * Real.sqrt 2) *
        (directionCut K n / (Real.sqrt n * Real.sqrt p)) := by ring
    _ ≤ (shiftConstant D ν * Real.sqrt p) *
        (directionCut K n / (Real.sqrt n * Real.sqrt p)) :=
      mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = _ := by field_simp

/-- The loss from the largest direction coordinate is harmless even when
raised to four times the fixed order. -/
theorem directionCut_rate (K : ℕ) (C : ℝ) :
    Tendsto (fun n : ℕ => (C*directionCut K n)^(4*K)/(n:ℝ)) atTop (𝓝 0) := by
  let b : ℝ := 1 / (8 * ((K:ℝ) + 1)) * ((4*K:ℕ):ℝ)
  have hb : 0 < 1-b := by
    apply sub_pos.mpr
    unfold b
    push_cast
    field_simp
    linarith only [Nat.cast_nonneg (α := ℝ) K]
  have h := ((tendsto_rpow_neg_atTop hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (C^(4*K))
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub_one hn'.ne',
    b, Real.rpow_mul_natCast hn'.le, directionCut, mul_pow, mul_div_assoc]

end GraphClustering.LocalLaw
end
