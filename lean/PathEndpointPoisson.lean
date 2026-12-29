module

public import LocalBase

/-! Poisson increments for the two exterior degree counts in Lemma 18. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {p q B : ℝ} {f : ℕ → ℝ}

def P (p : ℝ) (f : ℕ → ℝ) : ℝ := ∑' k, phi p k * f k

theorem phi_nn (hp : 0 ≤ p) (k : ℕ) : 0 ≤ phi p k := by unfold phi; positivity

theorem summable_P (hp : 0 ≤ p) (hf : ∀ k, |f k| ≤ B) :
    Summable fun k => phi p k * f k := by
  apply summable_abs_iff.mp
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((phi_hasSum p).summable.mul_right B)
  intro k
  rw [abs_mul, abs_of_nonneg (phi_nn hp k)]
  exact mul_le_mul_of_nonneg_left (hf k) (phi_nn hp k)

theorem P_bound (hp : 0 ≤ p) (hf : ∀ k, |f k| ≤ B) : |P p f| ≤ B := by
  have h := (summable_P hp hf).hasSum
  have g := (phi_hasSum p).mul_right B
  rw [one_mul] at g
  have he (k : ℕ) : |phi p k * f k| ≤ phi p k * B := by
    rw [abs_mul,abs_of_nonneg (phi_nn hp k)]
    exact mul_le_mul_of_nonneg_left (hf k) (phi_nn hp k)
  exact abs_le.mpr ⟨neg_le.mp (hasSum_le (fun k => (neg_le_abs _).trans (he k)) h.neg g),
    hasSum_le (fun k => (le_abs_self _).trans (he k)) h g⟩

theorem P_zero (f : ℕ → ℝ) : P 0 f = f 0 := by
  rw [P, tsum_eq_single 0]
  · simp [phi]
  · intro k hk
    simp [phi, zero_pow hk]

private theorem phi_add (p q : ℝ) (k : ℕ) :
    (∑ ij ∈ antidiagonal k, phi p ij.1 * phi q ij.2) = phi (p + q) k := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => phi p i * phi q j)]
  unfold phi
  rw [add_pow, mul_sum, sum_div]
  refine sum_congr rfl fun i hi => ?_
  have h := Nat.choose_mul_factorial_mul_factorial (show i ≤ k from Nat.le_of_lt_succ (mem_range.mp hi))
  have hc : (k.choose i : ℝ) * i.factorial * (k-i).factorial = k.factorial := by exact_mod_cast h
  rw [neg_add, Real.exp_add]
  field_simp
  rw [← hc]
  ring

theorem P_double (hp : 0 ≤ p) (hq : 0 ≤ q) {F : ℕ → ℕ → ℝ} (hF : ∀ i j, |F i j| ≤ B) :
    Summable (fun ij : ℕ × ℕ => phi p ij.1 * phi q ij.2 * F ij.1 ij.2) := by
  have hp' : Summable fun i => ‖phi p i‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phi_nn hp _)] using (phi_hasSum p).summable
  have hq' : Summable fun i => ‖phi q i‖ := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phi_nn hq _)] using (phi_hasSum q).summable
  have hs := summable_mul_of_summable_norm hp' hq'
  apply summable_abs_iff.mp
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (hs.mul_right B)
  intro ij
  have h := mul_nonneg (phi_nn hp ij.1) (phi_nn hq ij.2)
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_mul_of_nonneg_left (hF _ _) h

theorem P_comm (hp : 0 ≤ p) (hq : 0 ≤ q) {F : ℕ → ℕ → ℝ} (hF : ∀ i j, |F i j| ≤ B) :
    P p (fun i => P q (F i)) = P q (fun j => P p fun i => F i j) := by
  have h := Summable.tsum_comm (f := fun i j => phi p i * phi q j * F i j) (P_double hp hq hF)
  simp only [P, ← tsum_mul_left, ← mul_assoc]
  simpa only [mul_comm (phi q _) (phi p _)] using h.symm

theorem P_add (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : ∀ i, |f i| ≤ B) :
    P (p+q) f = P p (fun i => P q fun j => f (i+j)) := by
  let g (z : ℕ × ℕ) := phi p z.1 * phi q z.2 * f (z.1 + z.2)
  have hs : Summable g := P_double hp hq (fun i j => hf (i+j))
  let e : (Σ n : ℕ, ↥(antidiagonal n)) ≃ ℕ × ℕ :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd
  have hc := (e.summable_iff.mpr hs).tsum_sigma' (fun _ => (hasSum_fintype _).summable)
  change (∑' k, phi (p+q) k * f k) = ∑' i, phi p i * ∑' j, phi q j * f (i+j)
  simp only [← tsum_mul_left, ← mul_assoc]
  change _ = ∑' i, ∑' j, g (i,j)
  rw [← hs.tsum_prod, ← e.tsum_eq g]
  refine Eq.trans ?_ hc.symm
  apply tsum_congr
  intro k
  rw [← phi_add, sum_mul, tsum_fintype, ← sum_attach (antidiagonal k)]
  refine sum_congr rfl fun ij _ => ?_
  change _ = phi p ij.val.1 * phi q ij.val.2 * f (ij.val.1 + ij.val.2)
  rw [mem_antidiagonal.mp ij.property]

end GraphClustering.Path.Endpoint
end

