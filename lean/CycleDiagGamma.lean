module

public import CycleDiagGammaIndex
public import CycleDiagGammaRatio

/-! Appendix P (66). Exact labelled diagrams for the variance of Γ.
The term for each residual diagram is the unshifted four-trace term
multiplied by a number in [0,1] depending only on the matching. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Marked
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M} {ρ I ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype ρ] [DecidableEq ρ]

/-- The two successive copies of the ordered pair of pure scores. -/
def gammaData (A : I → Coordinate ι κ) (i j : I) : Fin 4 → Coordinate ι κ :=
  ![Multi.zeroOffset (A i), Multi.zeroOffset (A j),
    Multi.zeroOffset (A i), Multi.zeroOffset (A j)]

private def scalar (B : Fin 4 → Coordinate ι κ) (k : Fin 4 → Order M) :=
  ∏ r, (B r).c (k r).val / (2 * ((k r).val : ℝ))

private def slotProd (B : Fin 4 → Coordinate ι κ) (w : Pts k → ι × κ) :=
  ∏ r, slotWeight (B r).H (fun x => w ⟨r,x⟩) / cycleScale ι κ ^ (k r).val

private theorem term_of_full (B : Fin 4 → Coordinate ι κ) {f : Pts k → Pts k}
    (hf : Full f) :
    term B k f = scalar B k *
      ∑ w : Pts k → ι × κ, if ∀ a, w (f a) = w a then slotProd B w else 0 := by
  simp only [term, raw, scalar, slotProd, ite_eq_right (hf.moved _), prod_const_one, mul_one]

private theorem pair_weight (A : I → Coordinate ι κ) (s : I → ρ) (i j : I)
    (w : Pts k → ι × κ) :
    Gamma.weight (Gamma.beforeMark M A s i j (first w)) *
      Gamma.weight (Gamma.beforeMark M A s i j (second w)) =
        scalar (gammaData A i j) k * slotProd (gammaData A i j) w := by
  rw [Gamma.weight_beforeMark, Gamma.weight_beforeMark, scalar, slotProd, ← prod_mul_distrib]
  simp only [← mul_div_assoc]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  rw [mul_assoc]
  rfl

private theorem sum_one_pairing (A : I → Coordinate ι κ) (s : I → ρ) (i j : I)
    (f : Pts k → Pts k) :
    (∑ w : Pts k → ι × κ, Gamma.weight (Gamma.beforeMark M A s i j (first w)) *
      Gamma.weight (Gamma.beforeMark M A s i j (second w)) *
      (if Valid k false f ∧ Residual k f ∧ Fits (Expansion.entry ![s i,s j,s i,s j] w) f
       then gammaWeight k f else 0)) =
      if Valid k false f ∧ Shared ![s i,s j,s i,s j] f ∧ Residual k f
      then gammaWeight k f * term (gammaData A i j) k f else 0 := by
  by_cases h : Valid k false f ∧ Shared ![s i,s j,s i,s j] f ∧ Residual k f
  · rw [ite_eq_left h]
    by_cases hf : Full f
    · rw [term_of_full _ hf, mul_sum, mul_sum]
      refine sum_congr rfl fun w _ => ?_
      rw [pair_weight]
      simp only [fits_entry, h.1, h.2.1, h.2.2, true_and]
      split_ifs <;> ring
    · simp [gammaWeight, hf]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun w _ => ?_
    split
    · rename_i he
      exact (h ⟨he.1, ((fits_entry _ _ _).mp he.2.2).1, he.2.1⟩).elim
    · exact mul_zero _

theorem fourTraceSum_diagrams (M : ℕ) (A : I → Coordinate ι κ) (s : I → ρ) (i j : I) :
    Gamma.fourTraceSum M A s i j =
      ∑ k : Fin 4 → Order M, ∑ f : Pts k → Pts k,
        if Valid k false f ∧ Shared ![s i,s j,s i,s j] f ∧ Residual k f
        then gammaWeight k f * term (gammaData A i j) k f else 0 := by
  rw [indexed_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun f _ => sum_one_pairing A s i j f

end GraphClustering.Cycle.Diag
end
