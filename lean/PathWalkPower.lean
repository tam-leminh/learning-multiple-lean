module
public import PathWalkBudget
public import PathWalkFlatten

/-! Powers of the change at a single vertex. The edge indicators are deduplicated after multiplication. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree GraphClustering.Path.Basis Finset MeasureTheory Filter
open scoped Classical


variable {n L k j ℓ : ℕ} {η : Param ℓ} {H B D t τ : ℝ} {i : Fin n}
  {Q : Fin ℓ → Measure ℝ} {F : Mask j → Coeff n ℓ L j}

def rowsEquiv (k j n L : ℕ) : Family n L (k*j) ≃ (Fin k → Family n L j) where
  toFun p r := row p r
  invFun q z := q (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2
  left_inv p := by
    funext z
    exact congrArg p (finProdFinEquiv.apply_symm_apply z)
  right_inv q := by funext r v; simp [row]

def rowsCoeff (F : Mask j → Coeff n ℓ L j) (a : Fin k → Mask j) : Coeff n ℓ L (k*j) :=
  fun p x g u => ∏ r, F (a r) (row p r) x g u

theorem controlled_rows (hf : ∀ a, Controlled (some i) a H (F a)) (a : Fin k → Mask j) :
    Controlled (some i) (joinMask a) (H^k) (rowsCoeff F a) := by
  constructor
  · intro p x g
    exact Finset.measurable_prod _ (fun r _ => (hf (a r)).measurable (row p r) x g)
  · intro p x g u hu
    rw [rowsCoeff,abs_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod₀ (s := univ) (fun r _ => abs_nonneg (F (a r) (row p r) x g u))
        (fun r _ => (hf (a r)).bounded (row p r) x g u hu)
  · intro p u x g g' hg hg' he
    exact prod_congr rfl fun r _ => (hf (a r)).locality (row p r) u x g g' hg hg'
      (fun e h => he e (h.imp (fun h => ends_row p r h) (fun h => ends_row p r h)))
  · intro p hp x g u
    have h : ¬∀ r, Good (row p r) (some i) (a r) := fun he => hp (good_rows he)
    obtain ⟨r,hr⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ r) ((hf (a r)).support (row p r) hr x g u)

theorem poly_rows (η : Param ℓ) (i : Fin n) (t : ℝ) (F : Mask j → Coeff n ℓ L j)
    (a : Fin k → Mask j) (d : Fin n → Draw n ℓ) :
    poly η (some i) (joinMask a) (fun _ => t) (rowsCoeff F a) d =
      ∏ r, poly η (some i) (a r) (fun _ => t) (F (a r)) d := by
  unfold poly
  rw [Fintype.prod_sum, ← Equiv.sum_comp (rowsEquiv k j n L)]
  refine sum_congr rfl fun p _ => ?_
  have hw (x : Fin n → Label ℓ) (g : Graph n) :
      ∏ z, weight η x g t (p z) =
        ∏ r : Fin k, ∏ v : Fin j, weight η x g t (row p r v) := by
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    rfl
  simp only [values, rowsCoeff, rowsEquiv, Equiv.coe_fn_mk, prod_mul_distrib,
    indicator_rows, hw]

theorem poly_pow (η : Param ℓ) (i : Fin n) (t : ℝ) (F : Mask j → Coeff n ℓ L j)
    (k : ℕ) (d : Fin n → Draw n ℓ) :
    (∑ a, poly η (some i) a (fun _ => t) (F a) d)^k =
      ∑ a : Fin k → Mask j, poly η (some i) (joinMask a) (fun _ => t) (rowsCoeff F a) d := by
  simp_rw [poly_rows, ← Fintype.prod_sum (κ := fun _ : Fin k => Mask j)
    (fun _ a => poly η (some i) a (fun _ => t) (F a) d)]
  simp


def maskCost (j k : ℕ) (D : ℝ) := (Fintype.card (Fin k → Mask j) : ℝ) * D

theorem moment_poly (hi : Integrated η τ Q n) (hb : Budget η τ B Q n L (k*j) (H^k) D)
    (ht : |t| ≤ Pattern.interactionCap η B) (hf : ∀ a, Controlled (some i) a H (F a))
    (loss : (Fin n → Draw n ℓ) → ℝ)
    (he : ∀ᵐ d ∂Measure.pi (drawLaw η τ Q),
      loss d = ((∑ a, poly η (some i) a (fun _ => t) (F a) d) / n)^k) :
    Integrable loss (Measure.pi (drawLaw η τ Q)) ∧
      (∫ d, loss d ∂Measure.pi (drawLaw η τ Q)) ≤ maskCost j k D / (n:ℝ)^k := by
  let T := fun a : Fin k → Mask j => poly η (some i) (joinMask a) (fun _ => t) (rowsCoeff F a)
  have hint (a : Fin k → Mask j) : Integrable (T a) (Measure.pi (drawLaw η τ Q)) :=
    (hi (controlled_rows hf a)).1
  have heq : loss =ᵐ[Measure.pi (drawLaw η τ Q)]
      fun d => (∑ a, T a d) / (n:ℝ)^k := by
    filter_upwards [he] with d h
    rw [h,div_pow,poly_pow]
  refine ⟨((integrable_finsetSum univ (fun a _ => hint a)).div_const _).congr heq.symm,?_⟩
  rw [integral_congr_ae heq, integral_div, integral_finsetSum _ (fun a _ => hint a)]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hu (a : Fin k → Mask j) : (∫ d, T a d ∂Measure.pi (drawLaw η τ Q)) ≤ D :=
    (le_abs_self _).trans (by simpa [T] using hb.bound hi (fun _ => ht) (controlled_rows hf a))
  simpa [maskCost] using sum_le_sum (s := univ) (fun a _ => hu a)

end GraphClustering.Path.Walk
end
