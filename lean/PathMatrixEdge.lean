module

public import PathMatrix
public import DegreeGraph
public import DegreeMass

/-! Appendix N, Step 5. Edge averaging and endpoint size bias for the
comparison law. The functions of the indicator may depend on both endpoints.
-/

@[expose] public section
open GraphClustering.Degree
namespace GraphClustering.Path
noncomputable section

variable {n ℓ : ℕ}

/-- Conditional mean over a fair edge sign σ and a Bernoulli observation
with parameter p(1+τσ), given the two auxiliary propensities. -/
def edgeMean (p τ : ℝ) (f : ℝ → Bool → ℝ) : ℝ :=
  ((∑ a : Bool, coin (p * (1 + τ)) a * f 1 a) +
    (∑ a : Bool, coin (p * (1 - τ)) a * f (-1) a)) / 2

def bit (a : Bool) : ℝ := if a then 1 else 0

/-- Both identities in (45). -/
theorem edge_identities (p τ : ℝ) (F : Bool → ℝ) :
    edgeMean p τ (fun s a => s * (bit a - p) * F a) =
      τ * p * ((1-p) * F true + p * F false) ∧
    edgeMean p τ (fun _ a => (bit a - p)^2 * F a) =
      p * (1-p) * ((1-p) * F true + p * F false) := by
  simp [edgeMean, coin, bit]
  constructor <;> ring

/-- Error when replacing the expression in braces in (45) by F(1). -/
theorem endpoint_replacement {p C : ℝ} (hp : 0 ≤ p)
    {F : Bool → ℝ} (hb : ∀ a, |F a| ≤ C) :
    |((1-p) * F true + p * F false) - F true| ≤ 2 * C * p := by
  rw [show (1-p) * F true + p * F false - F true = (F false - F true) * p by ring,
    abs_mul, abs_of_nonneg hp]
  apply mul_le_mul_of_nonneg_right _ hp
  exact (abs_sub _ _).trans (by linarith [hb true, hb false])

/-- The sign of an open path telescopes before averaging the edges. -/
theorem path_sign (z : Fin n → ℝ) (hz : ∀ v, z v ^ 2 = 1) (j : ℕ)
    (p : Fin (j+1) → Fin n) :
    (∏ k : Fin j, z (p k.castSucc) * z (p k.succ)) = z (p 0) * z (p (Fin.last j)) := by
  induction j with
  | zero => simpa [sq] using (hz (p 0)).symm
  | succ j ih =>
    rw [Fin.prod_univ_succ]
    have h := ih (fun i => p i.succ)
    simp only [Fin.succ_last] at h
    simp only [Fin.castSucc_zero, Fin.castSucc_succ, h]
    calc
      _ = z (p 0) * z (p (Fin.last (j+1))) * z (p (Fin.succ 0)) ^ 2 := by ring
      _ = _ := by rw [hz, mul_one]

/-- The degree of the endpoint includes the incident path edge. -/
theorem size_bias_succ (η : Param ℓ) (k : ℕ) :
    sizeMass η (k+1) = ∑ i, η.1 i * (η.2 i / mean η) * phi (η.2 i) k := by
  unfold sizeMass mass
  rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : (↑(k+1 : ℕ) : ℝ) * phi (η.2 i) (k+1) = η.2 i * phi (η.2 i) k := by
    unfold phi
    rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [mul_left_comm, he]
  ring

/-- The mixture size-bias identity in Step 5, as an equality of expectations
for any bounded function. -/
theorem endpoint_size_bias [NeZero ℓ] {δ R : ℝ} {η : Param ℓ} (hδ : 0 < δ)
    (hη : InBox δ R η) {F : ℕ → ℝ} {C : ℝ} (hF : ∀ k, |F k| ≤ C) :
    (∑ i, η.1 i * (η.2 i / mean η) * ∑' k, phi (η.2 i) k * F (k+1)) =
      ∑' k, sizeMass η k * F k := by
  have hs (i : Fin ℓ) : Summable fun k => phi (η.2 i) k * F (k+1) := by
    refine Summable.of_norm_bounded ((phi_hasSum (η.2 i)).summable.mul_right C) ?_
    intro k
    have hp := (phi_pos (hδ.trans_le (hη.rate i)) k).le
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hF _) hp
  have hh := hasSum_sum (s := Finset.univ) fun i _ =>
    (hs i).hasSum.mul_left (η.1 i * (η.2 i / mean η))
  symm
  apply HasSum.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, show sizeMass η 0 = 0 by simp [sizeMass],
    zero_mul, sub_zero]
  refine hh.congr_fun fun k => ?_
  rw [size_bias_succ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The one-edge likelihood second moment used in Step 6, before (47). -/
theorem edge_second_ratio (p : ℝ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    (∑ a : Bool, coin q a * (coin p a / coin q a) ^ 2) =
      1 + (p - q) ^ 2 / (q * (1-q)) := by
  have hq := sub_pos.mpr h1
  simp [coin]
  field_simp
  ring

end
end GraphClustering.Path

