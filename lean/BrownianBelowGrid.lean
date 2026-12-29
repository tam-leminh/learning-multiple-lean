module

public import BrownianBelowRecursion
public import BrownianBelowNormal
public import Mathlib.Probability.Independence.Integration

/-! Restriction to a deterministic finite grid. Past observations form
a finite measurable vector up to null sets. Their independence of
the next increment gives a centered stopped contribution. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.BrownianBelow

open Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ} {v : ℕ → ℝ≥0} {i j l : ℕ} {b A c C : ℝ}

structure Grid (v : ℕ → ℝ≥0) (l : ℕ) (c C : ℝ) : Prop where
  positive : 0 < c
  zero : v 0 = 0
  gap : ∀ i < l, c ≤ (v (i+1):ℝ) - v i ∧ (v (i+1):ℝ) - v i ≤ C

theorem Grid.lower (hv : Grid v l c C) (hij : i ≤ j) (hj : j ≤ l) :
    c * ((j:ℝ)-i) ≤ (v j:ℝ) - v i := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    simp
  | succ j ih =>
    rcases hij.eq_or_lt with rfl | h
    · simp
    · rw [Nat.cast_add,Nat.cast_one]
      linarith only [ih (by omega) (by omega),(hv.gap j hj).1]

theorem Grid.mono (hv : Grid v l c C) (hij : i ≤ j) (hj : j ≤ l) :
    v i ≤ v j := by
  rw [← NNReal.coe_le_coe,← sub_nonneg]
  exact (mul_nonneg hv.positive.le (sub_nonneg.mpr (Nat.cast_le.mpr hij))).trans
    (hv.lower hij hj)

def variance (v : ℕ → ℝ≥0) (i j : ℕ) := nnDist (v j:ℝ) (v i:ℝ)

theorem Grid.variance_eq (hv : Grid v l c C) (hij : i ≤ j) (hj : j ≤ l) :
    (variance v i j : ℝ) = (v j:ℝ) - v i := by
  rw [variance, coe_nnDist, Real.dist_eq, abs_of_nonneg
    (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hv.mono hij hj)))]

def boundary (b A : ℝ) (i : ℕ) := b + A * root i

def record (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (n : ℕ) (ω : Ω) (i : Fin (n+1)) := W (v i) ω

def region (n : ℕ) (b A : ℝ) :=
  {x : Fin (n+1) → ℝ | ∀ i, 0 < i.val → x i ≤ boundary b A i}

def below (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b A : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∀ i ∈ Icc 1 n, W (v i) ω ≤ boundary b A i}

omit [MeasurableSpace Ω] in
theorem below_eq (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b A : ℝ) (n : ℕ) :
    below W v b A n = record W v n ⁻¹' region n b A := by
  ext ω
  exact ⟨fun h i hi => h i (mem_Icc.mpr ⟨hi,Nat.le_of_lt_succ i.isLt⟩),
    fun h i hi => h ⟨i,Nat.lt_succ_of_le (mem_Icc.mp hi).2⟩ (mem_Icc.mp hi).1⟩

omit [MeasurableSpace Ω] in
theorem below_mono (hij : i ≤ j) : below W v b A j ⊆ below W v b A i := by
  intro ω h k hk
  exact h k (mem_Icc.mpr ⟨(mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hij⟩)

theorem region_meas (n : ℕ) (b A : ℝ) : MeasurableSet (region n b A) := by
  simp only [region,Set.ofPred_forall]
  exact .iInter fun _ => .iInter fun _ => measurableSet_le (measurable_pi_apply _) measurable_const

theorem record_meas (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (n : ℕ) :
    AEMeasurable (record W v n) P := .of_eval fun _ => h.aemeasurable _

theorem below_meas (h : IsPreBrownianReal W P) (v : ℕ → ℝ≥0) (b A : ℝ) (n : ℕ) :
    NullMeasurableSet (below W v b A n) P := by
  rw [below_eq]
  exact (record_meas h _ _).nullMeasurableSet_preimage (region_meas _ _ _)

theorem Grid.indep (hv : Grid v l c C) (h : IsPreBrownianReal W P)
    (hij : i ≤ j) (hj : j ≤ l) :
    IndepFun (record W v i) (W (v j) - W (v i)) P := by
  let φ := fun (x : Set.Iic (v i) → ℝ) (a : Fin (i+1)) =>
    x ⟨v a,Set.mem_Iic.mpr (hv.mono (Nat.le_of_lt_succ a.isLt) (hij.trans hj))⟩
  have hm : Measurable φ := Measurable.of_eval fun _ => measurable_pi_apply _
  have hi := (h.indepFun_shift (v i)).symm.comp hm (measurable_pi_apply (v j-v i))
  unfold record
  simpa only [Function.comp_def, Function.eval, add_tsub_cancel_of_le (hv.mono hij hj),
    Pi.sub_def, φ] using hi

theorem Grid.indicator_centered (hv : Grid v l c C) (h : IsPreBrownianReal W P)
    (hij : i ≤ j) (hj : j ≤ l) (b A : ℝ) :
    ∫ ω, (below W v b A i).indicator (W (v j) - W (v i)) ω ∂P = 0 := by
  let f := (region i b A).indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator (region_meas _ _ _)
  have hi : IndepFun (f ∘ record W v i) (W (v j) - W (v i)) P :=
    (hv.indep h hij hj).comp hf measurable_id
  have hZ := h.hasLaw_sub (v j) (v i)
  have hh := hi.integral_mul_eq_mul_integral
    (hf.comp_aemeasurable (record_meas h v i)).aestronglyMeasurable
    hZ.aemeasurable.aestronglyMeasurable
  rw [centered hZ, mul_zero] at hh
  rw [← hh, below_eq]
  apply integral_congr_ae
  filter_upwards with ω
  by_cases hω : record W v i ω ∈ region i b A <;> simp [f, Set.indicator, hω]

omit [MeasurableSpace Ω] in
theorem below_zero (W : ℝ≥0 → Ω → ℝ) (v : ℕ → ℝ≥0) (b A : ℝ) :
    below W v b A 0 = Set.univ := by simp [below]

theorem root_zero : root 0 = 0 := by
  rw [root,Nat.cast_zero,Real.zero_rpow (by norm_num : (1/4:ℝ) ≠ 0)]

end GraphClustering.BrownianBelow
end
