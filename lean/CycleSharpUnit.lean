module

public import CycleDiagBounds
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Normalize the feature directions in (70). Absorbing the squared
length in the strength preserves every mean entry and the score level. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Matrix Finset

private theorem length_nonneg {κ : Type*} [Fintype κ] (u : κ → ℝ) :
    0 ≤ u ⬝ᵥ u := sum_nonneg fun i _ => mul_self_nonneg (u i)

/-- A zero direction can use any unit coordinate vector. -/
private theorem split_length {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hκ : 0 < Fintype.card κ) (u : κ → ℝ) :
    ∃ v : κ → ℝ, v ⬝ᵥ v = 1 ∧ u = Real.sqrt (u ⬝ᵥ u) • v := by
  rcases (length_nonneg u).eq_or_lt with hz | hp
  · obtain ⟨i⟩ := Fintype.card_pos_iff.mp hκ
    refine ⟨Pi.single i 1, by rw [dotProduct_single_one, Pi.single_eq_same], ?_⟩
    rw [← hz, Real.sqrt_zero, zero_smul]
    exact dotProduct_self_eq_zero.mp hz.symm
  · have hr := Real.sqrt_pos.mpr hp
    refine ⟨(Real.sqrt (u ⬝ᵥ u))⁻¹ • u, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        ← mul_assoc, ← sq, inv_pow, Real.sq_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {M : ℕ} {C L : ℝ}

theorem unit_coordinate (hC : 1 ≤ C) (hL : 1 ≤ L) (hκ : 0 < Fintype.card κ)
    (a : Coordinate ι κ) (ha : Bounds M C L a) :
    ∃ b : Coordinate ι κ, Bounds M (C^3) L b ∧ Real.sqrt (b.U ⬝ᵥ b.U) = 1 ∧
      b.H = a.H ∧ b.offset = a.offset ∧ b.level = a.level ∧ b.c = a.c := by
  obtain ⟨v,hv,hu⟩ := split_length hκ a.U
  let b : Coordinate ι κ := {a with
    ν := a.ν * (a.U ⬝ᵥ a.U)
    strength := mul_nonneg a.strength (length_nonneg _)
    U := v}
  have hunit : Real.sqrt (b.U ⬝ᵥ b.U) = 1 := by
    change Real.sqrt (v ⬝ᵥ v) = 1
    rw [hv, Real.sqrt_one]
  have hl : b.level = a.level := by
    change a.ν * (a.U ⬝ᵥ a.U) * (a.X ⬝ᵥ (a.H *ᵥ a.X)) * (v ⬝ᵥ v) = _
    rw [hv, Coordinate.level, signal]
    ring
  have hoff : b.offset = a.offset := by
    change shift (cycleScale ι κ) (a.ν * (a.U ⬝ᵥ a.U)) a.X v =
      shift (cycleScale ι κ) a.ν a.X a.U
    conv_rhs => rw [hu]
    have hn : 0 ≤ cycleScale ι κ * a.ν := mul_nonneg (Real.sqrt_nonneg _) a.strength
    rw [shift, shift, ← mul_assoc, Real.sqrt_mul hn, vecMulVec_smul, smul_smul]
  have hc : C ≤ C^3 := le_self_pow₀ hC (by decide)
  refine ⟨b, ?_, hunit, rfl, hoff, hl, rfl⟩
  refine ⟨ha.tr2, ha.tr4.trans (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)),
    ?_, ha.x.trans hc, hunit.trans_le (hC.trans hc),
    ha.hx.trans (mul_le_mul_of_nonneg_right hc (zero_le_one.trans hL)),
    ?_, fun k hk => (ha.coef k hk).trans hc⟩
  · have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) ha.u 2
    rw [Real.sq_sqrt (length_nonneg _)] at hh
    exact (mul_le_mul ha.nu hh (length_nonneg _) (zero_le_one.trans hC)).trans_eq (by ring)
  · rw [hl]
    exact ha.level.trans hc

variable [Fintype τ] [DecidableEq τ]

/-- The same diagram value with unit feature directions. The choice of
directions does not require validity or any restrictions on the pairing. -/
theorem unit_raw {A : τ → Coordinate ι κ} (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hκ : 0 < Fintype.card κ) (hA : ∀ i, Bounds M C L (A i))
    (k : τ → Order M) (f : Pts k → Pts k) :
    ∃ A' : τ → Coordinate ι κ, (∀ i, Bounds M (C^3) L (A' i)) ∧
      (∀ i, Real.sqrt ((A' i).U ⬝ᵥ (A' i).U) = 1) ∧ raw A' k f = raw A k f := by
  choose A' hB hU hH hoff _ _ using fun i => unit_coordinate hC hL hκ (A i) (hA i)
  exact ⟨A', hB, hU, by simp only [raw, hH, hoff]⟩

end GraphClustering.Cycle.Diag
end
