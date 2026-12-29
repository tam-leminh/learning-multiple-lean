module

public import CycleMean
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Lemma 31. Finite heat operators on real polynomials and the algebraic analogue of Gaussian integration by parts. No positivity condition is needed on the symmetric covariance. -/

@[expose] public section
noncomputable section
open Finset Matrix MvPolynomial
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {σ : Type} [Fintype σ]


abbrev Poly (σ : Type) := MvPolynomial σ ℝ

omit [Fintype σ] in
theorem pd_deg (i : σ) (P : Poly σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 := by
  apply Finset.sup_le
  intro d hd
  rw [mem_support_iff, coeff_pderiv] at hd
  have hd' := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hd))
  change Finsupp.degree (d + Finsupp.single i 1) ≤ P.totalDegree at hd'
  change Finsupp.degree d ≤ _
  rw [map_add, Finsupp.degree_single] at hd'
  omega

def drift (a : σ → ℝ) : Module.End ℝ (Poly σ) :=
  ∑ i, a i • (pderiv i).toLinearMap

theorem drift_apply (a : σ → ℝ) (P : Poly σ) :
    drift a P = ∑ i, a i • pderiv i P := by
  simp [drift, LinearMap.sum_apply]

def lap (K : Matrix σ σ ℝ) : Module.End ℝ (Poly σ) :=
  ∑ i, drift (K i) * (pderiv i).toLinearMap

theorem lap_apply (K : Matrix σ σ ℝ) (P : Poly σ) :
    lap K P = ∑ i, drift (K i) (pderiv i P) := by
  simp [lap, LinearMap.sum_apply]

theorem lap_comm (K : Matrix σ σ ℝ) (i : σ) (P : Poly σ) :
    pderiv i (lap K P) = lap K (pderiv i P) := by
  simp only [lap_apply, drift_apply, map_sum, Derivation.map_smul, pderiv_comm i]

theorem lap_drift (K : Matrix σ σ ℝ) (a : σ → ℝ) (P : Poly σ) :
    lap K (drift a P) = drift a (lap K P) := by
  simp only [drift_apply, map_sum, map_smul, lap_comm]

theorem lap_deg (K : Matrix σ σ ℝ) (P : Poly σ) :
    (lap K P).totalDegree ≤ P.totalDegree - 1 := by
  simp only [lap_apply, drift_apply]
  apply totalDegree_finsetSum_le
  intro i _
  apply totalDegree_finsetSum_le
  intro j _
  exact (totalDegree_smul_le _ _).trans <|
    (pd_deg j _).trans <| (Nat.sub_le _ _).trans (pd_deg i _)

theorem lap_X (K : Matrix σ σ ℝ) (hK : K.IsSymm) (i : σ) (P : Poly σ) :
    lap K (X i * P) = X i * lap K P + (2:ℝ) • drift (K i) P := by
  simp only [lap_apply, drift_apply, pderiv_mul, map_add, pderiv_X, Pi.single_apply]
  have hs (j : σ) : K j i = K i j := hK.apply i j
  simp only [ite_mul, one_mul, zero_mul, apply_ite (pderiv _), map_zero, smul_add,
    sum_add_distrib, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true, pderiv_one, sum_ite_irrel, sum_const_zero, hs, mul_sum,
    mul_smul_comm, two_smul]
  abel

def term (K : Matrix σ σ ℝ) (j : ℕ) : Module.End ℝ (Poly σ) :=
  ((2:ℝ) ^ j * j.factorial)⁻¹ • (lap K ^ j)

@[simp]
theorem term_zero (K : Matrix σ σ ℝ) (P : Poly σ) : term K 0 P = P := by
  simp [term]

theorem term_succ (K : Matrix σ σ ℝ) (j : ℕ) (P : Poly σ) :
    term K (j+1) P = (2 * (j+1:ℝ))⁻¹ • lap K (term K j P) := by
  simp only [term, pow_succ', mul_apply_eq_comp, LinearMap.smul_apply, map_smul, smul_smul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [← mul_inv]
  ring

theorem term_drift (K : Matrix σ σ ℝ) (a : σ → ℝ) (j : ℕ) (P : Poly σ) :
    term K j (drift a P) = drift a (term K j P) := by
  induction j with
  | zero => simp
  | succ j hj => rw [term_succ, hj, lap_drift, term_succ, map_smul]

theorem term_X (K : Matrix σ σ ℝ) (hK : K.IsSymm) (i : σ) (P : Poly σ) (j : ℕ) :
    term K (j+1) (X i * P) = X i * term K (j+1) P + term K j (drift (K i) P) := by
  induction j with
  | zero =>
    rw [term_succ, term_zero, term_succ, term_zero, term_zero, lap_X _ hK]
    simp only [Nat.cast_zero, zero_add, mul_one, smul_add, mul_smul_comm,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  | succ j hj =>
    rw [term_succ _ (j+1), hj, map_add, lap_X _ hK, ← term_drift, term_succ _ (j+1),
      term_succ K j (drift _ _)]
    simp only [Nat.cast_add, Nat.cast_one, smul_add, mul_smul_comm, smul_smul,
      add_assoc, ← add_smul]
    congr 2
    field_simp
    ring

theorem term_succ' (K : Matrix σ σ ℝ) (j : ℕ) (P : Poly σ) :
    term K (j+1) P = (2 * (j+1:ℝ))⁻¹ • term K j (lap K P) := by
  simp only [term, pow_succ, mul_apply_eq_comp, LinearMap.smul_apply, smul_smul,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  congr 1
  rw [← mul_inv]
  ring

theorem term_vanish (K : Matrix σ σ ℝ) {j : ℕ} {P : Poly σ} (h : P.totalDegree < j) :
    term K j P = 0 := by
  induction j generalizing P with
  | zero => omega
  | succ j hj =>
    rw [term_succ']
    rcases Nat.eq_zero_or_pos j with rfl|hj'
    · have hP := totalDegree_eq_zero_iff_eq_C.mp (show P.totalDegree = 0 by omega)
      rw [hP]
      simp [lap_apply]
    · rw [hj ((lap_deg K P).trans_lt (by omega)), smul_zero]

def jet (K : Matrix σ σ ℝ) (y : σ → ℝ) (n : ℕ) : Poly σ →ₗ[ℝ] ℝ :=
  (aeval y).toLinearMap.comp (∑ j ∈ range (n+1), term K j)

theorem jet_apply (K : Matrix σ σ ℝ) (y : σ → ℝ) (n : ℕ) (P : Poly σ) :
    jet K y n P = ∑ j ∈ range (n+1), eval y (term K j P) := by
  simp [jet, aeval_eq_eval]


theorem jet_eq (K : Matrix σ σ ℝ) (y : σ → ℝ) {P : Poly σ} {n : ℕ} (h : P.totalDegree ≤ n) :
    jet K y P.totalDegree P = jet K y n P := by
  simp only [jet_apply]
  exact sum_subset (range_mono (Nat.succ_le_succ h)) fun j _ hj => by
    rw [term_vanish K (show P.totalDegree < j by simp at hj; omega), map_zero]

/-- Apply exp(∑ Kᵢⱼ ∂ᵢ ∂ⱼ / 2) and evaluate at y. -/
def heat (K : Matrix σ σ ℝ) (y : σ → ℝ) : Poly σ →ₗ[ℝ] ℝ where
  toFun P := jet K y P.totalDegree P
  map_add' P Q := by
    rw [jet_eq K y (totalDegree_add P Q), jet_eq K y (le_max_left P.totalDegree Q.totalDegree),
      jet_eq K y (le_max_right P.totalDegree Q.totalDegree), map_add]
  map_smul' c P := by
    rw [jet_eq K y (totalDegree_smul_le c P), map_smul]
    rfl

theorem heat_eq (K : Matrix σ σ ℝ) (y : σ → ℝ) {P : Poly σ} {n : ℕ} (h : P.totalDegree ≤ n) :
    heat K y P = ∑ j ∈ range (n+1), eval y (term K j P) :=
  (jet_eq K y h).trans (jet_apply ..)

@[simp]
theorem heat_C (K : Matrix σ σ ℝ) (y : σ → ℝ) (c : ℝ) : heat K y (C c) = c := by
  rw [heat_eq K y (totalDegree_C c).le]
  simp

@[simp]
theorem heat_one (K : Matrix σ σ ℝ) (y : σ → ℝ) : heat K y 1 = 1 :=
  (map_one (C : ℝ →+* Poly σ)) ▸ heat_C K y 1

/-- Stein's identity, valid for singular and indefinite symmetric matrices as well. -/
theorem heat_X (K : Matrix σ σ ℝ) (hK : K.IsSymm) (y : σ → ℝ) (i : σ) (P : Poly σ) :
    heat K y (X i * P) = y i * heat K y P + heat K y (drift (K i) P) := by
  let n := max (drift (K i) P).totalDegree P.totalDegree
  have h₁ : (drift (K i) P).totalDegree ≤ n := le_max_left ..
  have h₂ : P.totalDegree ≤ n + 1 := (le_max_right ..).trans (Nat.le_succ _)
  have h₃ : (X i * P).totalDegree ≤ n + 1 :=
    (totalDegree_mul ..).trans (by rw [totalDegree_X, add_comm]; exact Nat.succ_le_succ (le_max_right ..))
  rw [heat_eq K y h₃, heat_eq K y h₁, heat_eq K y h₂, sum_range_succ', sum_range_succ' _ (n+1)]
  simp only [term_X _ hK, term_zero, map_add, map_mul, eval_X, mul_add, sum_add_distrib, mul_sum]
  abel

variable [DecidableEq σ]

def W (y : σ → ℝ) : Poly σ →ₗ[ℝ] ℝ := heat (-1) y

theorem W_X (y : σ → ℝ) (i : σ) (P : Poly σ) :
    W y (X i * P) = y i * W y P - W y (pderiv i P) := by
  have he : drift ((-1 : Matrix σ σ ℝ) i) P = -pderiv i P := by
    simp [drift_apply, Matrix.one_apply]
  rw [W, heat_X _ (Matrix.isSymm_one.neg), he, map_neg, sub_eq_add_neg]

theorem W_monomial (y : σ → ℝ) (d : σ →₀ ℕ) (c : ℝ) :
    W y (monomial d c) = c * ∏ i, He (d i) (y i) := by
  induction d using WellFounded.induction (measure (fun f : σ →₀ ℕ => Finsupp.degree f)).wf generalizing c with
  | h d ih =>
    by_cases hd : ∀ i, d i = 0
    · have hd' : d = 0 := Finsupp.ext hd
      simp [hd', W, He, monomial_zero']
    obtain ⟨i, hi⟩ := not_forall.mp hd
    let e := d - Finsupp.single i 1
    have hde : e + Finsupp.single i 1 = d := Finsupp.sub_add_single_one_cancel hi
    have hdi : d i = e i + 1 := by rw [← hde]; simp
    have he : Finsupp.degree e < Finsupp.degree d := by rw [← hde, map_add]; simp
    have hp : monomial d c = X i * monomial e c := by
      rw [X, monomial_mul_monomial, add_comm, hde, one_mul]
    have he' : Finsupp.degree (e - Finsupp.single i 1) < Finsupp.degree d :=
      lt_of_le_of_lt (by
        simp only [Finsupp.degree_eq_sum]
        apply sum_le_sum
        intro j _
        exact Nat.sub_le _ _) he
    rw [hp, W_X, pderiv_monomial, ih e he, ih _ he']
    have hrec (k : ℕ) : He (k+1) (y i) = y i * He k (y i) - k * He (k-1) (y i) := by
      simp [He, Polynomial.hermite_succ, Polynomial.derivative_hermite]
    rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ (fun j =>
      He ((e - Finsupp.single i 1 : σ →₀ ℕ) j) (y j)) (mem_univ i),
      ← mul_prod_erase _ (fun j => He (d j) (y j)) (mem_univ i), hdi, hrec]
    have hs (j : σ) (hj : j ∈ univ.erase i) : Finsupp.single i (1:ℕ) j = 0 :=
      Finsupp.single_eq_of_ne (mem_erase.mp hj).1
    have hf : ∏ j ∈ univ.erase i, He ((e - Finsupp.single i 1 : σ →₀ ℕ) j) (y j) =
        ∏ j ∈ univ.erase i, He (e j) (y j) := prod_congr rfl fun j hj => by
      simp only [Finsupp.tsub_apply, hs j hj, tsub_zero]
    have hg : ∏ j ∈ univ.erase i, He (d j) (y j) =
        ∏ j ∈ univ.erase i, He (e j) (y j) := prod_congr rfl fun j hj => by
      simp only [← hde, add_apply, hs j hj, add_zero]
    rw [hf, hg, Finsupp.tsub_apply e (Finsupp.single i 1) i, Finsupp.single_eq_same]
    ring

theorem W_eq (y : σ → ℝ) (P : Poly σ) : W y P = wick P y := by
  calc
    W y P = W y (∑ d ∈ P.support, monomial d (P.coeff d)) := congrArg (W y) P.as_sum
    _ = _ := by simp only [map_sum, W_monomial, wick]

end GraphClustering.Cycle.Compute
end
