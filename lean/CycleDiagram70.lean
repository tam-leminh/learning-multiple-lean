module

public import CycleSharpExcess
public import CycleSharpNet
public import CycleSharpUnit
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

theorem sharp_raw_prod (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hn : 0 < Fintype.card ι) (hm : 0 < Fintype.card κ)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k) {mix : Bool} (hf : Valid k mix f)
    (u : Pieces (mate k false) f) (v : Pieces (mate k true) f) :
    |raw A k f| ≤ ((Fintype.card ι : ℝ)^((u.longLoops:ℝ)/4) *
      (Fintype.card κ : ℝ)^((v.longLoops:ℝ)/4)) * ∏ a, sharpPosition A k f C L a := by
  have hN : 0 < cycleScale ι κ := by unfold cycleScale; positivity
  have hrow := sharp_netSum_bound Sigma.fst (reps k false) (fun i => (A i).H)
    (fun i => (A i).X) u (mate_inv k false) hf.inv (mate_fst k false)
    hf.cross (mem_reps_iff k false) hn hC hL (fun i => (A i).symm)
    (fun i => (hA i).tr2) (fun i => (hA i).tr4) (fun i => (hA i).hx)
  have hcol := sharp_netSum_bound Sigma.fst (reps k true) (fun _ => (1 : Matrix κ κ ℝ))
    (fun i => (A i).U) v (mate_inv k true) hf.inv (mate_fst k true)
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
  simp only [sharpPosition, prod_mul_distrib]
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hrow hcol (abs_nonneg _) ((abs_nonneg _).trans hrow)) hscale).trans_eq ?_
  rw [mul_mul_mul_comm, mul_left_comm, ← mul_assoc (∏ a : Pts k,
    if f a = a then Real.sqrt (A a.1).ν else cycleScale ι κ ^ (-(1:ℝ)/2))]

/-- Equation (70) for every residual diagram and both contraction decompositions. -/
theorem diagram70 (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hn : 0 < Fintype.card ι) (ha : Aspect ι κ C)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k) {mix : Bool} (hf : Valid k mix f)
    (hr : Residual k f) (u : Pieces (mate k false) f) (v : Pieces (mate k true) f) :
    let e := 2*P k f - R k f - 3*(u.longLoops + v.longLoops)
    |raw A k f| ≤ (C^3 * costConstant (C^3))^(P k f) *
      (L^(2*R k f) * (Fintype.card ι : ℝ)^(-((P k f:ℝ)+R k f)/3-(e:ℝ)/12)) := by
  dsimp only
  have hn' : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
  have hm' : (0:ℝ) < Fintype.card κ := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hC) h))
      (hn'.trans_le ha.lower)
  have hm : 0 < Fintype.card κ := by exact_mod_cast hm'
  obtain ⟨B,hB,hU,hraw⟩ := unit_raw hC hL hm hA k f
  have hc : 1 ≤ C^3 := one_le_pow₀ hC
  have hx : C ≤ C^3 := le_self_pow₀ hC (by decide)
  have hb : Aspect ι κ (C^3) :=
    ⟨ha.lower.trans (mul_le_mul_of_nonneg_right hx (by positivity)),
     ha.upper.trans (mul_le_mul_of_nonneg_right hx (by positivity))⟩
  rw [← hraw]
  refine (sharp_raw_prod hc hL hn hm B hB k f hf u v).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (sharp_exponent hc hn' hm' hb.upper hL (sharp_excess_eq k f hf hr u v))
  refine (prod_le_prod₀ (s := univ) (fun a _ => sharp_position_nonneg hc hL B k f a)
    (fun a _ => sharp_position_le hc hL hn' hm' hb B hB hU k f a)).trans ?_
  exact sharp_total hc hL hn' B hB k f (ends_false hf hr) (ends_true hf hr)
    (traces_le hf hr) (runs_le hf hr)

end GraphClustering.Cycle.Diag
end
