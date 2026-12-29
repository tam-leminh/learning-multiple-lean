module

public import PathSampleGraph
public import DegreeAveragesLaw

/-! The discrete marginal of the vertex sampler, obtained by summing out
the unselected table entries before sampling any additional variables. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path

open Degree Finset

variable {ℓ n : ℕ} {δ R τ : ℝ} {η : Param ℓ}

/-- Probability mass at each entire graph, conditional on all labels. -/
theorem tableGraph_mass (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) :
    (∑ T : Fin n → EdgeTable n ℓ,
      if tableGraph x T = g then ∏ i, tableMass η τ i (T i) else 0) =
        ∏ e, coin (edgeRate η τ x e) (g e) := by
  let w (i : Fin n) (T : EdgeTable n ℓ) :=
    if ∀ j, T (j, x i, x j) = g (i,j) then tableMass η τ i T else 0
  calc
    _ = ∑ T : Fin n → EdgeTable n ℓ, ∏ i, w i (T i) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases h : tableGraph x T = g
      · rw [ite_eq_left h]
        refine prod_congr rfl fun i _ => ?_
        exact (ite_eq_left (fun j => congrFun h (i,j))).symm
      rw [ite_eq_right h]
      obtain ⟨⟨i, j⟩, he⟩ := Function.ne_iff.mp h
      symm
      exact prod_eq_zero (mem_univ i) (ite_eq_right (fun hp => he (hp j)))
    _ = ∏ i, ∑ T, w i T := (Fintype.prod_sum (κ := fun _ => EdgeTable n ℓ) w).symm
    _ = _ := by
      rw [Fintype.prod_prod_type (fun e : Edge n => coin (edgeRate η τ x e) (g e))]
      exact prod_congr rfl fun i _ => tableMass_row η τ i x g

/-- Integrating over the independent table vectors gives the graph law for
every test function of the selected graph. -/
theorem tableGraph_avg (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (F : Graph n → ℝ) :
    ∑ T : Fin n → EdgeTable n ℓ, (∏ i, tableMass η τ i (T i)) * F (tableGraph x T) =
      edgeAvg (edgeRate η τ x) F := by
  unfold edgeAvg
  simp_rw [← tableGraph_mass η τ x, sum_mul]
  rw [sum_comm (s := (univ : Finset (Graph n)))]
  refine sum_congr rfl fun T _ => ?_
  simp [ite_mul]

abbrev GraphBlock (n ℓ : ℕ) := Label ℓ × EdgeTable n ℓ

def blockMass (η : Param ℓ) (τ : ℝ) (i : Fin n) (b : GraphBlock n ℓ) :=
  labelWeight η b.1 * tableMass η τ i b.2

theorem blockMass_total (hη : InBox δ R η) (τ : ℝ) (i : Fin n) :
    ∑ b, blockMass η τ i b = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [blockMass, ← mul_sum, tableMass_total, mul_one, label_total hη]

theorem blockMass_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2 * R ^ 2 / δ ≤ (n : ℝ)) (i : Fin n) (b : GraphBlock n ℓ) :
    0 ≤ blockMass η τ i b :=
  mul_nonneg (div_nonneg (hδ.le.trans (hη.weight b.1.1)) (by norm_num))
    (tableMass_nonneg hδ hη ht hn i b.2)

/-- Sampling independent blocks, one at each vertex, gives precisely the
joint law of the graph with its generating labels. -/
theorem tableGraph_joint (η : Param ℓ) (τ : ℝ) (F : (Fin n → Label ℓ) → Graph n → ℝ) :
    (∑ b : Fin n → GraphBlock n ℓ, (∏ i, blockMass η τ i (b i)) *
      F (fun i => (b i).1) (tableGraph (fun i => (b i).1) (fun i => (b i).2))) =
      jointAvg η τ F := by
  let e : ((Fin n → Label ℓ) × (Fin n → EdgeTable n ℓ)) ≃ (Fin n → GraphBlock n ℓ) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun b => (fun i => (b i).1, fun i => (b i).2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type, jointAvg]
  refine sum_congr rfl fun x _ => ?_
  simp only [e, Equiv.coe_fn_mk, blockMass, prod_mul_distrib, mul_assoc, ← mul_sum,
    tableGraph_avg]

end GraphClustering.Path
end
