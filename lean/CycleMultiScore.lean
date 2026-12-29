module

public import CycleMulti
public import CycleMeanJoint

/-! Exact moments of a linear combination of weighted scores. Both the
centered scores and their differences from pure noise use the same
finite expansion, with different sets of admissible noise positions. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle.Multi
noncomputable section

variable {I R ι κ : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def centeredScore (M : ℕ) (A : Coordinate ι κ) (mixed : Bool) (z : ι × κ → ℝ) : ℝ :=
  A.centered M z - (if mixed then weightedScore M A.c A.H (noiseMatrix z) else 0)

variable [Nonempty ι] [Nonempty κ]

omit [DecidableEq κ] in
theorem centeredScore_sum (M : ℕ) (A : Coordinate ι κ) (mixed : Bool) (z : ι × κ → ℝ) :
    centeredScore M A mixed z = ∑ k ∈ Icc 3 M, A.c k / (2*k) *
      centeredCycle k A.H A.offset mixed z := by
  have h0 : (if mixed then weightedScore M A.c A.H (noiseMatrix z) else 0) =
      ∑ k ∈ Icc 3 M, A.c k / (2*k) * (if mixed then cycle k A.H (noiseMatrix z) else 0) := by
    cases mixed <;> simp [weightedScore]
  rw [centeredScore, h0, Coordinate.centered, Coordinate.value, weightedScore,
    weightedMean, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun k hk => ?_
  have hk' : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp hk).1
  have hmean : fixedMean A.H A.offset k = A.level ^ k := by
    rw [fixedMean, ← integral_cycle, Coordinate.offset]
    exact cycle_mean A.H A.strength A.X A.U hk'
  rw [centeredCycle, hmean]
  ring

abbrev ScoreChoice (β : Type*) (M : ℕ) (mixed : Bool) :=
  Σ k : ↥(Icc 3 M), Choice β k.val mixed

def scoreAtom (M : ℕ) (A : Coordinate ι κ) (mixed : Bool)
    (r : R) (b : ℝ) (t : ScoreChoice (ι × κ) M mixed) : Atom (ι × κ) R :=
  let k := t.1.val
  letI : NeZero k := ⟨(lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp t.1.property).1).ne'⟩
  { scalar := b * (A.c k / (2*k)) * coeff A.H A.offset t.2
    replicate := r
    counts := degree t.2.1 t.2.2.val }

omit [Fintype R] [DecidableEq R] in
theorem scoreAtom_sum (M : ℕ) (A : Coordinate ι κ) (mixed : Bool)
    (r : R) (b : ℝ) (z : R → ι × κ → ℝ) :
    b * centeredScore M A mixed (z r) =
      ∑ t : ScoreChoice (ι × κ) M mixed, (scoreAtom M A mixed r b t).eval z := by
  rw [centeredScore_sum, mul_sum, ← sum_attach, Fintype.sum_sigma]
  refine sum_congr rfl fun k _ => ?_
  let _ : NeZero k.val := ⟨(lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp k.property).1).ne'⟩
  rw [centeredCycle_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  simp only [scoreAtom, Atom.eval, W]
  ring

abbrev JointChoice (β : Type*) (M : ℕ) (mixed : I → Bool) :=
  Σ i, ScoreChoice β M (mixed i)

def jointAtom (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (mixed : I → Bool) (a : JointChoice (ι × κ) M mixed) : Atom (ι × κ) R :=
  scoreAtom M (A a.1) (mixed a.1) (s a.1) (b a.1) a.2

/-- All powers, including signed odd moments, of a linear combination.
The case with every flag true expands the differences in Step 3.
With all flags false this gives the moments used in Step 4. -/
theorem integral_score_power (h M : ℕ) (A : I → Coordinate ι κ) (s : I → R)
    (b : I → ℝ) (mixed : I → Bool) :
    (∫ z, (∑ i, b i * centeredScore M (A i) (mixed i) (z (s i))) ^ h
        ∂Measure.pi (fun _ : R => noise (ι × κ))) =
      ∑ t : Fin h → JointChoice (ι × κ) M mixed, contract (fun j =>
        jointAtom M A s b mixed (t j)) := by
  let f (z : R → ι × κ → ℝ) := ∑ i, b i * centeredScore M (A i) (mixed i) (z (s i))
  have hf (z) : f z = ∑ t, (jointAtom M A s b mixed t).eval z := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => scoreAtom_sum M (A i) (mixed i) (s i) (b i) z
  have hprod := integral_expansion (T := fun _ : Fin h => JointChoice (ι × κ) M mixed)
    (fun _ => jointAtom M A s b mixed) (fun _ => f) (fun _ => hf)
  simpa only [prod_const, card_univ, Fintype.card_fin] using hprod

end
end GraphClustering.Cycle.Multi
