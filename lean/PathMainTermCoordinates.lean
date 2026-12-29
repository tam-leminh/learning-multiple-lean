module

public import PathMatrixResult

/-! Appendix N, (35) and Step 5 of Lean Lemma 18. Regroup the actual raw
vectors in the Hilbert space by path length, for arbitrary bounded degree
functions. The two interactions can have opposite signs. -/

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open GraphClustering.Degree
namespace GraphClustering.Path

variable {ℓ : ℕ} {η : Param ℓ} {H B δ R : ℝ} {e f : Candidate}

/-- Common bounds on the degree functions and the geometric ratio. -/
structure MainControlled (η : Param ℓ) (H B : ℝ) (e : Candidate) : Prop where
  g_le : ∀ k, |e.g k| ≤ H
  h_le : ∀ k, |e.h k| ≤ H
  t_le : |e.t| ≤ 1
  subcritical : cg η * e.t^2 ≤ B

def diagonalTerm (η : Param ℓ) (e f : Candidate) : ℝ :=
  ∑' k, mass η k * (e.g k * f.g k)

def endpointTerm (η : Param ℓ) (e f : Candidate) : ℝ :=
  ∑' k, sizeMass η k * (e.h k * f.h k)

/-- The length is j+1. The two endpoints have the size-biased degree law. -/
def pathTerm (η : Param ℓ) (e f : Candidate) (j : ℕ) : ℝ :=
  mean η * cg η ^ j * (e.t * f.t) ^ (j+1) * endpointTerm η e f ^ 2

private theorem weighted_pair {p a b : ℕ → ℝ} (hp : HasSum p 1) (hp₀ : ∀ i, 0 ≤ p i)
    (ha : ∀ i, |a i| ≤ H) (hb : ∀ i, |b i| ≤ H) :
    HasSum (fun i => p i * (a i * b i)) (∑' i, p i * (a i * b i)) ∧
      |∑' i, p i * (a i * b i)| ≤ H^2 := by
  have h := hp.mul_right (H ^ 2)
  rw [one_mul] at h
  have hle (i : ℕ) : |p i * (a i * b i)| ≤ p i * H^2 := by
    rw [abs_mul, abs_of_nonneg (hp₀ i), abs_mul, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (ha i) (hb i) (abs_nonneg _) ((abs_nonneg _).trans (ha i))) (hp₀ i)
  have hs : HasSum (fun i => p i * (a i * b i)) (∑' i, p i * (a i * b i)) :=
    (Summable.of_norm_bounded h.summable (fun i => by rw [Real.norm_eq_abs]; exact hle i)).hasSum
  refine ⟨hs, abs_le.mpr ⟨?_, ?_⟩⟩
  · exact neg_le.mp (hasSum_le (fun i => (neg_le_abs _).trans (hle i)) hs.neg h)
  · exact hasSum_le (fun i => (le_abs_self _).trans (hle i)) hs h

private theorem product_series {α γ : Type*} {a : α → ℝ} {b : γ → ℝ} {x y : ℝ}
    (ha : HasSum a x) (hb : HasSum b y) :
    HasSum (fun p : α × γ => a p.1 * b p.2) (x * y) := by
  apply ha.mul hb
  apply summable_abs_iff.mp
  simp only [abs_mul]
  exact ha.summable.abs.mul_of_nonneg hb.summable.abs (fun _ => abs_nonneg _)
    (fun _ => abs_nonneg _)

variable [NeZero ℓ]

theorem coordinate_product_hasSum (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) :
    HasSum (fun i => coordinate η e i * coordinate η f i)
      (diagonalTerm η e f + ∑' j, pathTerm η e f j) := by
  have hD := (mean_pos hδ hη).le
  have hc := (cg_pos hδ hη).le
  have hJ := (weighted_pair (sizeMass_hasSum hδ hη) (sizeMass_nonneg hδ hη)
    he.h_le hf.h_le).1
  have hP := profilePaths_hasSum hc (he.subcritical.trans_lt hB)
    (hf.subcritical.trans_lt hB) (mean η) 1
  simp only [one_pow, mul_one] at hP
  refine HasSum.sum ?_ ?_
  · refine (weighted_pair (mass_hasSum hη) (fun i => (mass_pos hδ hη i).le)
      he.g_le hf.g_le).1.congr_fun ?_
    intro i
    simp only [Function.comp_apply, coordinate,
      mul_mul_mul_comm (Real.sqrt _) (e.g i) (Real.sqrt _) (f.g i),
      Real.mul_self_sqrt (mass_pos hδ hη i).le]
  · have ht := (hP.mul_right (endpointTerm η e f ^ 2)).tsum_eq
    rw [show (∑' j, pathTerm η e f j) = _ from ht]
    rw [sq]
    refine (product_series hP (product_series hJ hJ)).congr_fun ?_
    rintro ⟨j,i,u⟩
    simp only [Function.comp_apply, coordinate, mul_pow]
    have hs := Real.sq_sqrt (mul_nonneg hD (pow_nonneg hc j))
    have hs' := Real.sq_sqrt
      (mul_nonneg (sizeMass_nonneg hδ hη i) (sizeMass_nonneg hδ hη u))
    calc
      _ = (Real.sqrt (mean η * cg η ^ j)) ^ 2 *
          (Real.sqrt (sizeMass η i * sizeMass η u)) ^ 2 *
          (e.t ^ (j + 1) * f.t ^ (j + 1)) *
          (e.h i * f.h i * e.h u * f.h u) := by ring
      _ = _ := by rw [hs, hs']; ring

theorem controlled_summable (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) :
    Summable (fun i => coordinate η e i ^ 2) := by
  simpa only [sq] using (coordinate_product_hasSum hδ hη hB he he).summable

theorem vector_inner_expansion (hδ : 0 < δ) (hη : InBox δ R η) (hB : B < 1)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) :
    ⟪vector η e, vector η f⟫ = diagonalTerm η e f + ∑' j, pathTerm η e f j := by
  unfold vector
  rw [dite_eq_left (controlled_summable hδ hη hB he),
    dite_eq_left (controlled_summable hδ hη hB hf), lift_inner]
  exact (coordinate_product_hasSum hδ hη hB he hf).tsum_eq

/-- The model-specific functions q,r obey the generic bounds. -/
theorem fromTriple_controlled {τ : ℝ} {a : Triple ℓ}
    (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ ≤ 1) (hH : 4 ≤ H)
    (ha : Admissible η τ B a) : MainControlled η H B (fromTriple η a) := by
  refine ⟨?_, ?_, ha.abs_le.trans hτ, ha.subcritical⟩
  · intro k
    rw [fromTriple, abs_of_nonneg (avg_nonneg hδ hη ha.q_nonneg k)]
    exact (avg_le hδ hη ha.q_le k).trans hH
  · intro k
    rw [fromTriple, abs_of_nonneg (avg_nonneg hδ hη ha.r_nonneg k)]
    exact (avg_le hδ hη ha.r_le k).trans (by linarith)

/-- The path terms have a uniform geometric bound, without any sign
restriction on the endpoint functions or interactions. -/
theorem pathTerm_bound (hδ : 0 < δ) (hη : InBox δ R η)
    (he : MainControlled η H B e) (hf : MainControlled η H B f) (j : ℕ) :
    |pathTerm η e f j| ≤ R * H^4 * B^j := by
  have hD := (mean_pos hδ hη).le
  have hc := (cg_pos hδ hη).le
  have hR : mean η ≤ R := by
    calc
      _ ≤ ∑ i, η.1 i * R := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate_le i) (hδ.le.trans (hη.weight i))
      _ = _ := by rw [← Finset.sum_mul, hη.total, one_mul]
  have hJ : |endpointTerm η e f| ≤ H^2 := (weighted_pair (sizeMass_hasSum hδ hη)
    (sizeMass_nonneg hδ hη) he.h_le hf.h_le).2
  have ht : |e.t * f.t| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul he.t_le hf.t_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hr : |cg η * (e.t * f.t)| ≤ B := by
    rw [abs_le]
    constructor
    · linarith only [he.subcritical, hf.subcritical, mul_nonneg hc (sq_nonneg (e.t + f.t))]
    · linarith only [he.subcritical, hf.subcritical, mul_nonneg hc (sq_nonneg (e.t - f.t))]
  have hpath : pathTerm η e f j =
      mean η * (e.t * f.t) * endpointTerm η e f ^ 2 * (cg η * (e.t * f.t)) ^ j := by
    rw [pathTerm, pow_succ, mul_pow (cg η)]
    ring
  rw [hpath, abs_mul, abs_mul, abs_mul, abs_of_nonneg hD, abs_pow, abs_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (abs_nonneg _) hr _) (by positivity)
    (mul_nonneg (hD.trans hR) (by positivity))
  rw [show H^4 = (H^2)^2 by ring]
  exact mul_le_mul ((mul_le_of_le_one_right hD ht).trans hR)
    (pow_le_pow_left₀ (abs_nonneg _) hJ _) (by positivity) (hD.trans hR)

end GraphClustering.Path
end
