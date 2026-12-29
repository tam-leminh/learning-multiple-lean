module

public import PathBasisVertex

/-! Appendix N, Step 2. Isolating a vertex in the adjacency matrix still
leaves centered weights at absent edges. Explicitly exclude the vertex
at every position on every path, including zero-length paths. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis
open Finset Matrix MeasureTheory PairTest

variable {n j D L ℓ : ℕ}

/-- The two alternatives partition the paths, with true for avoidance. -/
def partFactorAt (W : Mat n) (k : Fin n → ℕ) (t₀ : ℝ) (i : Fin n) (r : Index D L) (avoid : Bool) : Mat n :=
  Matrix.of fun v w =>
    if k v = r.1.1.val ∧ k w = r.1.2.val then
      if r.2.val = 0 then (if v = w ∧ decide (v ≠ i) = avoid then 1 else 0)
      else t₀ ^ r.2.val * ∑ p : Fin (r.2.val + 1) → Fin n,
        if (Function.Injective p ∧ p 0 = v ∧ p (Fin.last r.2.val) = w) ∧
            decide (∀ k, p k ≠ i) = avoid then product W p else 0
    else 0

def partFactor (d : Data n) (t₀ : ℝ) (i : Fin n) (r : Index D L) (avoid : Bool) : Mat n :=
  partFactorAt (centered d) (degree d) t₀ i r avoid

theorem avoiding_weights {W W' : Mat n} (k : Fin n → ℕ) (t₀ : ℝ) (i : Fin n)
    (r : Index D L) (h : ∀ v w, v ≠ i → w ≠ i → W v w = W' v w) :
    partFactorAt W k t₀ i r true = partFactorAt W' k t₀ i r true := by
  ext v w
  simp only [partFactorAt, Matrix.of_apply]
  split
  · split
    · rfl
    · apply congrArg (_ * ·)
      refine sum_congr rfl fun p _ => ?_
      split
      · rename_i hp
        have hx := of_decide_eq_true hp.2
        exact prod_congr rfl fun a _ => h _ _ (hx _) (hx _)
      · rfl
  · rfl

theorem factor_partition (d : Data n) (t₀ : ℝ) (i : Fin n) (r : Index D L) :
    factor d t₀ r = ∑ a : Bool, partFactor d t₀ i r a := by
  ext v w
  simp only [Fintype.sum_bool, Matrix.add_apply, factor, partFactor, partFactorAt, Matrix.of_apply]
  split
  · split
    · by_cases hv : v = i <;> simp [hv]
    · rw [← mul_add, ← sum_add_distrib, coefficient]
      apply congrArg (_ * ·)
      refine sum_congr rfl fun p _ => ?_
      by_cases hp : ∀ k, p k ≠ i <;> simp [hp]
  · simp

private theorem chain_sum (M : Fin j → Bool → Mat n) :
    chain (fun k => ∑ a, M k a) =
      ∑ z : Fin j → Bool, chain (fun k => M k (z k)) := by
  induction j with
  | zero => simp [chain]
  | succ j ih =>
    let e := Fin.consEquiv (n := j) (fun _ => Bool)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have step (A : Fin (j+1) → Mat n) :
        chain A = A 0 * chain (fun k : Fin j => A k.succ) := by
      simp only [chain, List.ofFn_succ, List.prod_cons]
    rw [step, ih (fun k => M k.succ), Finset.sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [step]
    change _ = M 0 (Fin.cons (α := fun _ : Fin (j+1) => Bool) a z 0) * chain (fun k : Fin j => M k.succ (Fin.cons (α := fun _ : Fin (j+1) => Bool) a z k.succ))
    simp only [Fin.cons_zero, Fin.cons_succ]

def partElement (opened : Bool) (η : Degree.Param ℓ) (t₀ : ℝ) (r : Word j D L)
    (i : Fin n) (z : Fin j → Bool) (v : Vertex n ℓ) : ℝ :=
  functional opened v (chain (fun k => partFactor (dataAt η v) t₀ i (r k) (z k)))

theorem partElement_measurable (opened : Bool) (η : Degree.Param ℓ) (t₀ : ℝ)
    (r : Word j D L) (i : Fin n) (z : Fin j → Bool) :
    Measurable (partElement opened η t₀ r i z) := by
  apply measurable_from_prod_countable_right
  rintro ⟨x,g,h⟩
  let M := chain (fun k => partFactor (fromGraph η g h) t₀ i (r k) (z k))
  cases opened with
  | false =>
    exact measurable_const (a := M.trace / n)
  | true =>
    change Measurable (fun b => form M (vertexSignal x b))
    have hx := continuous_vertexSignal x
    exact (hx.dotProduct (continuous_const.matrix_mulVec hx)).measurable

theorem element_partition (opened : Bool) (η : Degree.Param ℓ) (t₀ : ℝ)
    (r : Word j D L) (i : Fin n) (v : Vertex n ℓ) :
    element opened η t₀ r v = ∑ z : Fin j → Bool, partElement opened η t₀ r i z v := by
  unfold element term
  simp_rw [factor_partition _ _ i]
  rw [chain_sum (fun k => partFactor (dataAt η v) t₀ i (r k)), map_sum]
  rfl

/-- Walks touching the deleted vertex contribute in full. On all other
walks only the data-dependent factors have to be differenced. -/
theorem element_difference (opened : Bool) (η : Degree.Param ℓ) (t₀ : ℝ)
    (r : Word j D L) (i : Fin n) (v w : Vertex n ℓ) :
    element opened η t₀ r v - partElement opened η t₀ r i (fun _ => true) w =
      (∑ z ∈ univ.erase (fun _ : Fin j => true), partElement opened η t₀ r i z v) +
      (partElement opened η t₀ r i (fun _ => true) v -
        partElement opened η t₀ r i (fun _ => true) w) := by
  rw [element_partition _ _ _ _ i, ← sum_erase_add _ _ (mem_univ (fun _ : Fin j => true)),
    add_sub_assoc]

end GraphClustering.Path.Basis
end
