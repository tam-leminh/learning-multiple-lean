module

public import CycleEigenTV
public import CycleMultiPairs
public import CycleMultiCentered

/-! Appendix P. In (66) each differentiated trace contributes a scalar,
a marked position and the Hermite counts after deleting that position.
The products below keep the four trace labels distinct. -/

@[expose] public section
open Finset MeasureTheory ProbabilityTheory
namespace GraphClustering.Cycle.Gamma
noncomputable section

/-- A weighted Hermite monomial on all entries of the concatenated noise. -/
structure Term (σ : Type*) where
  scalar : ℝ
  counts : σ → ℕ

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def Term.eval (a : Term σ) (z : σ → ℝ) : ℝ :=
  a.scalar * ∏ l, He (a.counts l) (z l)

/-- The multiplicity counts all choices of the differentiated slot. -/
def Term.mark (a : Term σ) (l : σ) : Term σ :=
  ⟨a.scalar * a.counts l, Multi.lower a.counts l⟩

omit [DecidableEq σ] in
theorem Term.poly (a : Term σ) : NoisePoly a.eval :=
  (NoisePoly.const a.scalar).mul (chaos_poly a.counts (Function.Embedding.refl σ))

theorem Term.coord (a : Term σ) (l : σ) :
    coordDeriv l a.eval = (a.mark l).eval := by
  let e := Function.Embedding.refl σ
  change coordDeriv (e l) (fun z => a.scalar * chaos a.counts e z) = _
  rw [coordDeriv_const_mul_noisePoly (chaos_poly a.counts e), coordDeriv_chaos]
  funext z
  have he : (∏ j, He (Multi.lower a.counts l j) (z j)) =
      He (a.counts l - 1) (z l) * ∏ j ∈ univ.erase l, He (a.counts j) (z j) := by
    rw [← mul_prod_erase _ _ (mem_univ l)]
    simp only [Multi.lower, Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  simp only [eval, mark, he, e, Function.Embedding.refl_apply, mul_assoc]

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- A finite pairing count for each noise coordinate. -/
def contract (a : J → Term σ) : ℝ :=
  (∏ j, (a j).scalar) * ∏ l, (Multi.crossCount (fun j => (a j).counts l) : ℝ)

omit [DecidableEq σ] in
theorem integral_contract (a : J → Term σ) :
    (∫ z, ∏ j, (a j).eval z ∂noise σ) = contract a := by
  have he (z : σ → ℝ) : (∏ j, (a j).eval z) =
      (∏ j, (a j).scalar) * ∏ l, Multi.heProduct (fun j => (a j).counts l) (z l) := by
    simp only [Term.eval, prod_mul_distrib, Multi.heProduct]
    rw [prod_comm (f := fun j l => He ((a j).counts l) (z l))]
  simp only [he]
  rw [integral_const_mul, noise, integral_fintype_prod_eq_prod (E := fun _ => ℝ)
    (fun l => Multi.heProduct (fun j => (a j).counts l))]
  simp only [Multi.integral_heProduct, contract]

abbrev Pair (σ : Type*) := Term σ × Term σ

def value (a : Pair σ) (z : σ → ℝ) : ℝ := a.1.eval z * a.2.eval z

def linked (a b : Pair σ) : ℝ :=
  contract ![a.1, a.2, b.1, b.2] - contract ![a.1, a.2] * contract ![b.1, b.2]

omit [DecidableEq σ] in
theorem integral_pair (a : Pair σ) :
    (∫ z, value a z ∂noise σ) = contract ![a.1, a.2] := by
  rw [← integral_contract]
  simp [Fin.prod_univ_succ, value]

omit [DecidableEq σ] in
theorem integral_two_pairs (a b : Pair σ) :
    (∫ z, value a z * value b z ∂noise σ) = contract ![a.1, a.2, b.1, b.2] := by
  rw [← integral_contract]
  simp [Fin.prod_univ_succ, value, mul_assoc]

omit [DecidableEq σ] in
theorem variance_pairs {T : Type*} [Fintype T] (a : T → Pair σ) :
    Var[fun z => ∑ t, value (a t) z; noise σ] = ∑ t, ∑ u, linked (a t) (a u) := by
  let _ : IsProbabilityMeasure (noise σ) := by unfold noise; infer_instance
  have hp (t : T) : NoisePoly (value (a t)) := (a t).1.poly.mul (a t).2.poly
  have h (t u : T) := ((hp t).mul (hp u)).integrable
  have hs := NoisePoly.sum (s := univ) (F := fun t => value (a t)) fun t _ => hp t
  rw [variance_eq_sub (hs.memLp 2 (by simp)), integral_finsetSum _ (fun t _ => (hp t).integrable)]
  simp only [Pi.pow_apply, sq, sum_mul]
  simp only [mul_sum]
  rw [integral_finsetSum _ (fun t _ => integrable_finsetSum _ (fun u _ => h t u)),
    ← sum_sub_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [integral_finsetSum _ (fun u _ => h t u), ← sum_sub_distrib]
  simp only [integral_two_pairs, integral_pair, linked]

end
end GraphClustering.Cycle.Gamma
