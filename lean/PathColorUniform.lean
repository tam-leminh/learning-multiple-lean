module

public import PathColorVariance
public import PathColorWork

/-! Uniform Frobenius approximation in the interaction t. All lengths are
sampled together. A single Markov bound on the sum of squared coefficient
errors controls the supremum over the whole interval. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset

variable {n j L R : ℕ} {d : Data n} {B : Mat n} {D t ε : ℝ}

abbrev Draws (n L R : ℕ) := (k : Fin L) → Fin R → Coloring n (k.val+1)

def approximate (d : Data n) (C : Draws n L R) (t : ℝ) (v w : Fin n) : ℝ :=
  ∑ k : Fin L, t^(k.val+1) * matrixMean (centered d) (C k) v w

def pathError (d : Data n) (C : Draws n L R) (t : ℝ) : ℝ :=
  Real.sqrt (sqNorm fun v w => approximate d C t v w - paths d L t v w)

def budget (d : Data n) (C : Draws n L R) : ℝ :=
  L * ∑ k, sqError (centered d) (C k)

theorem budget_nonneg (d : Data n) (C : Draws n L R) : 0 ≤ budget d C := by
  unfold budget sqError sqNorm
  exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

theorem pathError_le (d : Data n) (C : Draws n L R) (ht : |t| ≤ 1) :
    pathError d C t ≤ Real.sqrt (budget d C) := by
  let diff (v w : Fin n) (k : Fin L) :=
    matrixMean (centered d) (C k) v w - coefficient (centered d) (k.val+1) v w
  have ht' : (∑ k : Fin L, (t^(k.val+1))^2) ≤ (L : ℝ) := by
    calc
      _ ≤ ∑ _k : Fin L, (1:ℝ) := by
        refine sum_le_sum fun k _ => ?_
        rw [← sq_abs, abs_pow]
        exact pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) ht)
      _ = _ := by simp
  have h (v w : Fin n) :
      (approximate d C t v w - paths d L t v w)^2 ≤ L * ∑ k, diff v w k ^ 2 := by
    simp only [approximate, paths, Matrix.of_apply, ← Fin.sum_univ_eq_sum_range,
      ← sum_sub_distrib, ← mul_sub]
    exact (sum_mul_sq_le_sq_mul_sq univ (fun k : Fin L => t^(k.val+1)) (diff v w)).trans
      (mul_le_mul_of_nonneg_right ht' (sum_nonneg fun _ _ => sq_nonneg _))
  apply Real.sqrt_le_sqrt
  apply (sum_le_sum (s := univ) fun v _ => sum_le_sum (s := univ) fun w _ => h v w).trans_eq
  simp only [← mul_sum]
  unfold budget
  congr 1
  rw [sum_comm (s := (univ : Finset (Fin n))) (t := (univ : Finset (Fin n)))]
  calc
    _ = ∑ w, ∑ k, ∑ v, diff v w k ^ 2 := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ k, ∑ w, ∑ v, diff v w k ^ 2 := sum_comm
    _ = _ := sum_congr rfl fun _ _ => sum_comm

theorem coefficient_mse (hB : ∀ v w, |centered d v w| ≤ B v w)
    (hR : 0 < R) (hj : j ≤ L) (hT : total B j ≤ D) :
    avg (fun c : Fin R → Coloring n j => sqError (centered d) c) ≤
      D^2 * Real.exp (2*L+2) / R := by
  have h0 : 0 ≤ total B j := by
    let c : Coloring n j := fun _ => 0
    exact (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _).trans
      (colorful_abs_sum hB c)
  have hp : 0 ≤ D := h0.trans hT
  refine (matrixMean_mse hB j hR).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have hρ : (rho j)⁻¹ ≤ Real.exp (L+1) :=
    (rho_inv_le j).trans (Real.exp_le_exp.mpr (by exact_mod_cast Nat.add_le_add_right hj 1))
  rw [div_eq_mul_inv, mul_pow, show (2:ℝ) * L + 2 = (L+1:ℝ)+(L+1:ℝ) by ring,
    Real.exp_add, ← sq]
  exact mul_le_mul (pow_le_pow_left₀ h0 hT 2)
    (pow_le_pow_left₀ (inv_nonneg.mpr (rho_pos _).le) hρ 2) (sq_nonneg _) (sq_nonneg _)

private theorem avg_at (k : Fin L) (f : (Fin R → Coloring n (k.val+1)) → ℝ) :
    avg (fun C : Draws n L R => f (C k)) = avg f := by
  let e := Equiv.piSplitAt k (fun i : Fin L => Fin R → Coloring n (i.val+1))
  change avg (fun C => f (e C).1) = _
  rw [avg_equiv e (fun x => f x.1), avg_prod]
  simp only [avg_const]

theorem budget_mean (hB : ∀ v w, |centered d v w| ≤ B v w)
    (hR : 0 < R) (hT : ∀ j, 1 ≤ j → j ≤ L → total B j ≤ D) :
    avg (fun C : Draws n L R => budget d C) ≤
      (L:ℝ)^2 * (D^2 * Real.exp (2*L+2) / R) := by
  have h (k : Fin L) : avg (fun C : Draws n L R => sqError (centered d) (C k)) ≤
      D^2 * Real.exp (2*L+2) / R := by
    rw [avg_at k (fun c => sqError (centered d) c)]
    exact coefficient_mse hB hR k.isLt (hT _ (Nat.succ_pos _) k.isLt)
  simp only [budget, mul_comm (L:ℝ), avg_mul, avg_sum]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) fun k _ => h k)
    (Nat.cast_nonneg L)).trans_eq
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

open scoped Classical in
/-- Conditional probability of failure for even one interaction in [−1,1].
Set ε = n⁻⁴ and D = n raised to the path envelope exponent from Step 7. -/
theorem uniform_path_tail (hB : ∀ v w, |centered d v w| ≤ B v w)
    (hR : 0 < R) (hT : ∀ j, 1 ≤ j → j ≤ L → total B j ≤ D) (hε : 0 < ε) :
    avg (fun C : Draws n L R =>
      if ∃ t, |t| ≤ 1 ∧ ε < pathError d C t then 1 else 0) ≤
       (L:ℝ)^2 * (D^2 * Real.exp (2*L+2) / R) / ε^2 := by
  apply (le_div_iff₀ (sq_pos_of_pos hε)).mpr
  rw [← avg_mul]
  refine le_trans (avg_mono ?_) (budget_mean hB hR hT)
  intro C
  split
  next h =>
    obtain ⟨u,hu,hbad⟩ := h
    have hlt := hbad.trans_le (pathError_le d C hu)
    rw [one_mul]
    exact (pow_le_pow_left₀ hε.le hlt.le 2).trans_eq (Real.sq_sqrt (budget_nonneg d C))
  next =>
    rw [zero_mul]
    exact budget_nonneg d C

end GraphClustering.Path.Color
end
