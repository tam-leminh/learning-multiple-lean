module

public import CycleLoopRows
public import CyclePair
public import CycleMean

/-! Appendix P, equation (56). Each complete match contributes the same
trace factor, including matches that reverse the orientation of the cycle. -/

@[expose] public section
noncomputable section
open Matrix Finset
namespace GraphClustering.Cycle

variable {ι κ : Type*} {k : ℕ} [NeZero k]


private theorem complete_rows (σ : CompletePair k) :
    Function.Bijective (fun i => (σ.1 (i,false)).1) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨?_, rfl⟩
  intro i
  obtain ⟨⟨j, _|_⟩, h⟩ := σ.1.surjective (i,false)
  · exact ⟨j, congrArg Prod.fst h⟩
  · refine ⟨j, ?_⟩
    have h' := σ.2.1 (j,true)
    rw [h] at h'
    exact congrArg Prod.fst h'

private theorem col_constraints (w : Slot k → ι × κ) :
    (∀ i, (w (i,true)).2 = (w (i+1,false)).2) ↔
    ∀ z, (w z).2 = (w (colMate z)).2 := by
  constructor
  · rintro h ⟨i,_|_⟩
    · simpa [colMate] using (h (i-1)).symm
    · exact h i
  · exact fun h i => h (i,true)

private theorem complete_columns (w : Slot k → ι × κ) (σ : CompletePair k) :
    (∀ i, (w (σ.1 (i,true))).2 = (w (σ.1 (i+1,false))).2) ↔
    ∀ i, (w (i,true)).2 = (w (i+1,false)).2 := by
  refine (col_constraints (w ∘ σ.1)).trans (Iff.trans ?_ (col_constraints w).symm)
  simp only [Function.comp_apply, σ.2.2]
  constructor
  · intro h z
    obtain ⟨p,rfl⟩ := σ.1.surjective z
    exact h p
  · exact fun h z => h (σ.1 z)

variable [DecidableEq κ]

/-- Any complete match preserves a symmetric slot weight. -/
theorem slotWeight_complete {J : Matrix ι ι ℝ} (hJ : J.IsSymm)
    (w : Slot k → ι × κ) (σ : CompletePair k) :
    slotWeight J (w ∘ σ.1) = slotWeight J w := by
  simp only [slotWeight, prod_mul_distrib, prod_boole, mem_univ, forall_const,
    Function.comp_apply, complete_columns w σ]
  congr 1
  let e := Equiv.ofBijective _ (complete_rows σ)
  apply Fintype.prod_equiv e
  intro i
  have h : σ.1 (i,true) = rowMate (σ.1 (i,false)) := σ.2.1 (i,false)
  rw [h]
  simp only [e, Equiv.ofBijective_apply]
  rcases σ.1 (i,false) with ⟨j,_|_⟩
  · rfl
  · exact hJ.apply _ _


variable [Fintype ι] [Fintype κ]

/-- The second trace reads the first trace's slot array through the
matching. Each of the two scores contributes a factor N⁻ᵏ. -/
def pairContribution (κ : Type*) [Fintype κ] [DecidableEq κ]
    (H J : Matrix ι ι ℝ) (σ : Equiv.Perm (Slot k)) : ℝ :=
  (∑ w : Slot k → ι × κ, slotWeight H w * slotWeight J (w ∘ σ)) /
    (cycleScale ι κ ^ k * cycleScale ι κ ^ k)

theorem complete_pair_contribution [Nonempty ι] [Nonempty κ]
    (H : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (σ : CompletePair k) :
    pairContribution κ H J σ.1 = (trace (H * J) / Fintype.card ι)^k := by
  simp only [pairContribution, slotWeight_complete hJ _ σ]
  rw [slotWeight_inner k H hJ, ← mul_pow (cycleScale ι κ), cycleScale,
    Real.mul_self_sqrt (by positivity), mul_pow, div_pow]
  rw [mul_comm ((Fintype.card ι : ℝ) ^ k), mul_div_mul_left _ _ (by positivity)]

/-- The order-k term of (56) from all the complete matches of two traces
sharing noise. The other diagrams are separate. -/
theorem complete_pair_weighted_sum [Nonempty ι] [Nonempty κ]
    (H : Matrix ι ι ℝ) {J : Matrix ι ι ℝ} (hJ : J.IsSymm) (a b : ℝ) :
    (∑ σ : CompletePair k, (a / (2*k)) * (b / (2*k)) * pairContribution κ H J σ.1) =
      a*b / (2*k) * (trace (H * J) / Fintype.card ι)^k := by
  simp only [complete_pair_contribution H hJ, sum_const, card_univ, card_completePair,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  have hk : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne k)
  field_simp

end GraphClustering.Cycle
end
