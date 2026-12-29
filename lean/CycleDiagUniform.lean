module

public import CycleDiagBounds

/-! Appendix P. The coordinate hypotheses give uniform bounds over all
orders up to M by controlling the M-th power of the signal level. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

structure Hyp (M : ℕ) (C L : ℝ) (A : Coordinate ι κ) : Prop where
  tr2 : (A.H ^ 2).trace = Fintype.card ι
  tr4 : (A.H ^ 4).trace ≤ C * Fintype.card ι
  nu : A.ν ≤ C
  x : Real.sqrt (A.X ⬝ᵥ A.X) ≤ C
  u : Real.sqrt (A.U ⬝ᵥ A.U) ≤ C
  hx : Real.sqrt ((A.H *ᵥ A.X) ⬝ᵥ (A.H *ᵥ A.X)) ≤ C * L
  level : |A.level| ≤ 1 + C * L * (Fintype.card ι : ℝ)^(-(1:ℝ)/3)
  coef : ∀ k ∈ Icc 3 M, |A.c k| ≤ C

variable {M : ℕ} {C D L : ℝ} {A : Coordinate ι κ}

theorem Bounds.mono (hA : Bounds M C L A) (hCD : C ≤ D) (hL : 1 ≤ L) :
    Bounds M D L A :=
  ⟨hA.tr2, hA.tr4.trans (mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg _)),
    hA.nu.trans hCD, hA.x.trans hCD, hA.u.trans hCD,
    hA.hx.trans (mul_le_mul_of_nonneg_right hCD (zero_le_one.trans hL)),
    hA.level.trans hCD, fun k hk => (hA.coef k hk).trans hCD⟩

omit [DecidableEq ι] in
theorem Aspect.mono (ha : Aspect ι κ C) (hCD : C ≤ D) : Aspect ι κ D :=
  ⟨ha.lower.trans (mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg _)),
    ha.upper.trans (mul_le_mul_of_nonneg_right hCD (Nat.cast_nonneg _))⟩

private theorem le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)

omit [DecidableEq ι] in
theorem Aspect.exp (ha : Aspect ι κ C) : Aspect ι κ (Real.exp C) :=
  ha.mono (le_exp _)

theorem Hyp.bounds (hA : Hyp M C L A) (hC : 1 ≤ C) (hL : 1 ≤ L)
    (ha : cycleError M (Fintype.card ι) L ≤ 1) :
    Bounds M (Real.exp C) L A := by
  have he := le_exp C
  refine ⟨hA.tr2, hA.tr4.trans (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)),
    hA.nu.trans he, hA.x.trans he, hA.u.trans he,
    hA.hx.trans (mul_le_mul_of_nonneg_right he (zero_le_one.trans hL)),
    ?_, fun k hk => (hA.coef k hk).trans he⟩
  let r := (Fintype.card ι : ℝ)^(-(1:ℝ)/3)
  have hr : 0 ≤ r := by unfold r; positivity
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hl : 0 ≤ L := zero_le_one.trans hL
  have hm : max 1 |A.level| ≤ Real.exp (C * L * r) := by
    refine (max_le (le_add_of_nonneg_right (by positivity)) hA.level).trans ?_
    rw [add_comm]
    exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hm M).trans ?_
  rw [← Real.exp_natCast_mul, Real.exp_le_exp]
  calc
    _ = C * ((M:ℝ) * r * L) := by ring
    _ ≤ C * ((M:ℝ) * r * L^2) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by nlinarith : L ≤ L^2) (by positivity)) hc
    _ ≤ C := mul_le_of_le_one_right hc ha

theorem l1_bound {I : Type} [Fintype I] (b : I → ℝ) {C : ℝ} (hC : 1 ≤ C)
    (hc : ((univ.filter fun i => b i ≠ 0).card : ℝ) ≤ C)
    (hb : ∀ i, |b i| ≤ C) : ∑ i, |b i| ≤ C^2 := by
  rw [← sum_filter_ne_zero]
  simp only [ne_eq, abs_eq_zero]
  refine (sum_le_sum fun i _ => hb i).trans ?_
  rw [sum_const, nsmul_eq_mul, sq]
  exact mul_le_mul_of_nonneg_right hc (zero_le_one.trans hC)

end GraphClustering.Cycle.Diag
end
