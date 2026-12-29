module

public import CycleGammaBase

/-! Expand each noise derivative of a pure score over orders and slot
assignments. The two traces in a pair use the same distinguished entry. -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory
namespace GraphClustering.Cycle.Gamma
noncomputable section

variable {ι κ I R : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    [Fintype R] [DecidableEq R]

/-- One trace with every position occupied by a noise entry. -/
abbrev TraceChoice (β : Type*) (M : ℕ) := Σ k : ↥(Icc 3 M), Slot k.val → β

/-- One pair of labelled traces and the common entry of their two marked slots. -/
abbrev PairChoice (β R : Type*) (M : ℕ) :=
  (R × β) × TraceChoice β M × TraceChoice β M

variable (M : ℕ)

def traceTerm (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (r : R)
    (t : TraceChoice (ι × κ) M) : Term (R × ι × κ) :=
  let k := t.1.val
  letI : NeZero k := ⟨(lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp t.1.property).1).ne'⟩
  { scalar := a k / (2*k) * slotWeight H t.2 / cycleScale ι κ ^ k
    counts := fun l => if r = l.1 then Multi.degree t.2 univ l.2 else 0 }

theorem weightedScore_eq (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (r : R) (z : R × ι × κ → ℝ) :
    weightedScore M a H (noiseMatrix (fun p => z (r,p))) =
      ∑ t, (traceTerm M a H r t).eval z := by
  rw [weightedScore, ← sum_attach, Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  let _ : NeZero k.val := ⟨(lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp k.property).1).ne'⟩
  rw [Multi.cycle_slots, sum_div, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [Term.eval, Fintype.prod_prod_type, prod_eq_single r]
  · simp only [traceTerm, ite_true, Multi.W, noiseMatrix, Matrix.of_apply]
    ring
  · intro q _ hq
    simp [traceTerm, Ne.symm hq, He]
  · simp

theorem coord_weightedScore (a : ℕ → ℝ) (H : Matrix ι ι ℝ) (r : R) (l : R × ι × κ) :
    coordDeriv l (fun z : R × ι × κ → ℝ =>
      weightedScore M a H (noiseMatrix (fun p => z (r,p)))) =
      fun z => ∑ t, ((traceTerm M a H r t).mark l).eval z := by
  rw [funext (weightedScore_eq M a H r), coordDeriv_sum_noisePoly
    (f := fun t => (traceTerm M a H r t).eval) (fun t _ => (traceTerm M a H r t).poly)]
  simp only [Term.coord]

variable (A : I → Coordinate ι κ) (s : I → R) (i j : I)

/-- One ordered pair of differentiated traces. The first is from D* and
hence its coefficient contains the extra inverse eigenvalue. -/
def markedPair (u : PairChoice (ι × κ) R M) : Pair (R × ι × κ) :=
  ((traceTerm M (fun k => (A i).c k / (2*k)) (A i).H (s i) u.2.1).mark u.1,
    (traceTerm M (A j).c (A j).H (s j) u.2.2).mark u.1)

theorem pureGamma_eq (z : R × ι × κ → ℝ) :
    pureGamma M A s i j z = ∑ u, value (markedPair M A s i j u) z := by
  rw [Fintype.sum_prod_type]
  unfold pureGamma scoreGamma inverseScore unshiftedScore
  refine sum_congr rfl fun l _ => ?_
  change coordDeriv l (fun y : R × ι × κ → ℝ =>
      weightedScore M (fun k => (A i).c k / (2*k)) (A i).H (noiseMatrix (fun p => y (s i,p)))) z *
    coordDeriv l (fun y : R × ι × κ → ℝ =>
      weightedScore M (A j).c (A j).H (noiseMatrix (fun p => y (s j,p)))) z = _
  rw [coord_weightedScore, coord_weightedScore, Fintype.sum_prod_type]
  simp only [sum_mul]
  simp only [mul_sum, markedPair, value]

/-- Four-trace contraction, with exactly the product of the two
disconnected contractions subtracted inside the sum. -/
def fourTraceSum : ℝ :=
  ∑ u, ∑ v, linked (markedPair M A s i j u) (markedPair M A s i j v)

theorem variance_pureGamma :
    Var[pureGamma M A s i j; noise (R × ι × κ)] = fourTraceSum M A s i j := by
  rw [funext (pureGamma_eq M A s i j)]
  exact variance_pairs (markedPair M A s i j)

theorem pureGamma_eq_zero (hs : s i ≠ s j) :
    pureGamma M A s i j = fun _ => 0 := by
  funext z
  rw [pureGamma_eq]
  refine sum_eq_zero fun u _ => ?_
  by_cases h : s i = u.1.1
  · have hj : s j ≠ u.1.1 := fun he => hs (h.trans he.symm)
    simp [value, markedPair, Term.eval, Term.mark, traceTerm, hj]
  · simp [value, markedPair, Term.eval, Term.mark, traceTerm, h]

theorem fourTraceSum_eq_zero (hs : s i ≠ s j) : fourTraceSum M A s i j = 0 := by
  rw [← variance_pureGamma, pureGamma_eq_zero M A s i j hs, variance_eq_integral (by fun_prop)]
  simp

end
end GraphClustering.Cycle.Gamma
