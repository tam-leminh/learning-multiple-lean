module

public import CycleDiagCostSlot
public import CycleDiagSplitSlots
public import CycleDiagNet

/-! Appendix P, Step 2. Bound the full diagram by multiplying the
row and column estimates, accounting for the normalization at each
position and counting the break incidences of each kind. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {τ ι κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {M : ℕ} {C L : ℝ}

theorem raw_le_prod (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hn : 0 < Fintype.card ι) (hm : 0 < Fintype.card κ)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k) {mix : Bool} (hf : Valid k mix f) :
    |raw A k f| ≤ ∏ a, positionCost A k f C L a := by
  have hN : 0 < cycleScale ι κ := by unfold cycleScale; positivity
  have hrow := netSum_bound Sigma.fst (reps k false) (fun i => (A i).H)
    (fun i => (A i).X) (mate_inv k false) hf.inv (mate_fst k false)
    hf.cross (mem_reps_iff k false) hn hC hL (fun i => (A i).symm)
    (fun i => (hA i).tr2) (fun i => (hA i).tr4) (fun i => (hA i).hx)
  have hcol := netSum_bound Sigma.fst (reps k true) (fun _ => (1 : Matrix κ κ ℝ))
    (fun i => (A i).U) (mate_inv k true) hf.inv (mate_fst k true)
    hf.cross (mem_reps_iff k true) hm hC hL (fun _ => Matrix.isSymm_one)
    (fun _ => by simp) (fun _ => by
      simpa using le_mul_of_one_le_left (Nat.cast_nonneg (Fintype.card κ) : (0:ℝ) ≤ _) hC)
    (fun i => by
      rw [one_mulVec]
      exact (hA i).u.trans (le_mul_of_one_le_right (zero_le_one.trans hC) hL))

  have hscale : 0 ≤ ∏ a : Pts k, if f a = a then Real.sqrt (A a.1).ν
      else cycleScale ι κ ^ (-(1:ℝ)/2) :=
    prod_nonneg fun _ _ => by split <;> positivity
  rw [raw_eq_netSum_slots A k f hN, abs_mul, abs_mul, abs_of_nonneg hscale]
  simp only [positionCost, prod_mul_distrib]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hrow hcol (abs_nonneg _) ((abs_nonneg _).trans hrow)) hscale

/-- The cost grows exponentially in the number of paired strings, with
no exponential cost in the trace lengths. The estimate is valid for
either mixing flag and for unequal row and column dimensions. -/
theorem raw_le (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hn : 0 < Fintype.card ι) (ha : Aspect ι κ C)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k) {mix : Bool} (hf : Valid k mix f)
    {p r : ℕ} (hp : ends k f false = 4*p) (hr : ends k f true = 2*r)
    (ht : Fintype.card τ ≤ 2*p) (hrp : r ≤ 2*p) :
    |raw A k f| ≤ costConstant C ^ p *
      (L^(3*r) * (Fintype.card ι : ℝ)^(-((p:ℝ)+r)/3)) := by
  have hn' : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hm' : (0:ℝ) < Fintype.card κ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hC) h))
      (hn'.trans_le ha.lower)
  have hm : 0 < Fintype.card κ := by exact_mod_cast hm'
  refine (raw_le_prod hC hL hn hm A hA k f hf).trans ?_
  refine (prod_le_prod₀ (s := univ) (fun a _ => position_cost_nonneg hC hL A k f a)
    (fun a _ => position_cost_le hC hL hn' hm' ha A hA k f a)).trans ?_
  exact cost_total hC hL hn' A hA k f hp hr ht hrp

end GraphClustering.Cycle.Diag
end
