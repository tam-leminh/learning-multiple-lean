module

public import PathColor

/-! Conditional mean square error for repeated independent colorings.
The product of R independent uniforms is uniform on the space of R-tuples. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset

variable {X : Type*} [Fintype X] {R : ℕ}

theorem avg_add (f g : X → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by
  unfold avg
  rw [sum_add_distrib, add_div]

theorem avg_sub (f g : X → ℝ) :
    avg (fun x => f x - g x) = avg f - avg g := by
  unfold avg
  rw [sum_sub_distrib, sub_div]

theorem avg_div (f : X → ℝ) (b : ℝ) :
    avg (fun x => f x / b) = avg f / b := by
  simp only [div_eq_mul_inv, avg_mul]

variable [Nonempty X]

private theorem centered_moments (g : X → ℝ) (hg : avg g = 0) (R : ℕ) :
    avg (fun c : Fin R → X => ∑ i, g (c i)) = 0 ∧
    avg (fun c : Fin R → X => (∑ i, g (c i)) ^ 2) = R * avg (fun x => g x ^ 2) := by
  induction R with
  | zero => simp [avg_const]
  | succ R ih =>
    let e := Fin.consEquiv (n := R) (fun _ => X)
    have h (x : X) : avg (fun c : Fin R → X => (g x + ∑ i, g (c i)) ^ 2) =
        g x ^ 2 + R * avg (fun y => g y ^ 2) := by
      simp only [show ∀ s : ℝ, (g x + s)^2 = g x ^ 2 + s * (2*g x) + s ^ 2
        from fun _ => by ring, avg_add, avg_const, avg_mul, ih.1, ih.2, zero_mul, add_zero]
    constructor
    · rw [← avg_equiv e, avg_prod]
      change avg (fun x => avg (fun c : Fin R → X => ∑ i, g (Fin.cons x c i))) = _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
        avg_add, avg_const, ih.1, add_zero, hg]
    · rw [← avg_equiv e, avg_prod]
      change avg (fun x => avg (fun c : Fin R → X => (∑ i, g (Fin.cons x c i)) ^ 2)) = _
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, h, avg_add,
        avg_const, Nat.cast_add, Nat.cast_one]
      ring

def sampleMean (f : X → ℝ) (c : Fin R → X) : ℝ := (∑ i, f (c i)) / R

theorem sampleMean_mse (f : X → ℝ) (hR : 0 < R) :
    avg (fun c : Fin R → X => (sampleMean f c - avg f)^2) =
      (avg (fun x => f x ^ 2) - (avg f)^2) / R := by
  let g := fun x => f x - avg f
  have hg : avg g = 0 := by simp only [g, avg_sub, avg_const, sub_self]
  have hv : avg (fun x => g x ^ 2) = avg (fun x => f x ^ 2) - (avg f)^2 := by
    simp only [g, show ∀ a b : ℝ, (a-b)^2 = a^2 - a*(2*b) + b^2 from fun _ _ => by ring,
      avg_add, avg_sub, avg_mul, avg_const]
    ring
  have h (c : Fin R → X) : (sampleMean f c - avg f)^2 = (∑ i, g (c i)) ^ 2 / (R:ℝ)^2 := by
    simp only [sampleMean, g, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  simp only [h, avg_div, (centered_moments g hg R).2, hv]
  field_simp

variable {n j : ℕ}

/-- The ordered simple-path sum T_j, with a nonnegative envelope B for
the absolute centered edge weights. -/
def total (B : Mat n) (j : ℕ) : ℝ :=
  ∑ p : Fin (j+1) → Fin n, if Function.Injective p then product B p else 0

def sqNorm (A : Fin n → Fin n → ℝ) : ℝ := ∑ v, ∑ w, A v w ^ 2

theorem colorful_abs_sum {W B : Mat n} (hB : ∀ v w, |W v w| ≤ B v w)
    (c : Coloring n j) : ∑ v, ∑ w, |colorful W c v w| ≤ total B j := by
  let F (v w : Fin n) (p : Fin (j+1) → Fin n) :=
    if Function.Injective (c ∘ p) ∧ p 0 = v ∧ p (Fin.last j) = w then product W p else 0
  have h (p : Fin (j+1) → Fin n) :
      ∑ v, ∑ w, |F v w p| ≤ if Function.Injective p then product B p else 0 := by
    have hb : |product W p| ≤ product B p := by
      unfold product
      rw [Finset.abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hB _ _)
    by_cases hp : Function.Injective (c ∘ p)
    · have hi : Function.Injective p := hp.of_comp
      simp only [F, hp, ite_and, abs_ite, abs_zero, hi, ↓reduceIte]
      simpa using hb
    · simp only [F, hp, false_and, ↓reduceIte, abs_zero, sum_const_zero]
      split
      · exact (abs_nonneg _).trans hb
      · exact le_rfl
  calc
    _ ≤ ∑ v, ∑ w, ∑ p, |F v w p| := sum_le_sum fun v _ =>
      sum_le_sum fun w _ => abs_sum_le_sum_abs _ _
    _ = ∑ p, ∑ v, ∑ w, |F v w p| := by
      simp_rw [sum_comm (s := (univ : Finset (Fin n)))
        (t := (univ : Finset (Fin (j+1) → Fin n)))]
    _ ≤ _ := sum_le_sum fun p _ => h p

private theorem sq_sum_bound (f : Fin n → ℝ) :
    ∑ i, f i ^ 2 ≤ (∑ i, |f i|) ^ 2 := by
  rw [pow_two, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← sq_abs, sq]
  exact mul_le_mul_of_nonneg_left (single_le_sum (f := fun i => |f i|)
    (fun _ _ => abs_nonneg _) (mem_univ i)) (abs_nonneg _)

theorem estimate_sqNorm_le {W B : Mat n} (hB : ∀ v w, |W v w| ≤ B v w)
    (c : Coloring n j) : sqNorm (estimate W c) ≤ (total B j / rho j)^2 := by
  calc
    _ ≤ ∑ v, (∑ w, |estimate W c v w|) ^ 2 := sum_le_sum fun v _ => sq_sum_bound _
    _ ≤ (∑ v, ∑ w, |estimate W c v w|) ^ 2 := by
      have h := sq_sum_bound (fun v => ∑ w, |estimate W c v w|)
      have hnon (v : Fin n) : 0 ≤ ∑ w, |estimate W c v w| := sum_nonneg fun _ _ => abs_nonneg _
      simpa only [abs_of_nonneg (hnon _)] using h
    _ ≤ _ := by
      apply pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      simp only [estimate, abs_div, abs_of_pos (rho_pos j)]
      simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (colorful_abs_sum hB c) (inv_nonneg.mpr (rho_pos j).le)

def matrixMean (W : Mat n) (c : Fin R → Coloring n j) (v w : Fin n) : ℝ :=
  sampleMean (fun a => estimate W a v w) c

def sqError (W : Mat n) (c : Fin R → Coloring n j) : ℝ :=
  sqNorm (fun v w => matrixMean W c v w - coefficient W j v w)

/-- Conditional mean squared Frobenius error for R independent colorings. -/
theorem matrixMean_mse {W B : Mat n} (hB : ∀ v w, |W v w| ≤ B v w)
    (j : ℕ) (hR : 0 < R) :
    avg (fun c : Fin R → Coloring n j => sqError W c) ≤ (total B j / rho j)^2 / R := by
  have h (v w : Fin n) : avg (fun c : Fin R → Coloring n j =>
      (matrixMean W c v w - coefficient W j v w)^2) ≤
        avg (fun c : Coloring n j => estimate W c v w ^ 2) / R := by
    unfold matrixMean
    rw [← estimate_unbiased, sampleMean_mse _ hR]
    exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (Nat.cast_nonneg _)
  calc
    _ ≤ ∑ v, ∑ w, avg (fun c : Coloring n j => estimate W c v w ^ 2) / R := by
      simp only [sqError, sqNorm, avg_sum]
      exact sum_le_sum fun v _ => sum_le_sum fun w _ => h v w
    _ = avg (fun c : Coloring n j => sqNorm (estimate W c)) / R := by
      simp only [sqNorm, avg_sum, div_eq_mul_inv, ← sum_mul]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact (avg_mono fun c => estimate_sqNorm_le hB c).trans_eq (avg_const _)

theorem matrixMean_unbiased (W : Mat n) (j : ℕ) (hR : 0 < R) (v w : Fin n) :
    avg (fun c : Fin R → Coloring n j => matrixMean W c v w) = coefficient W j v w := by
  let f := fun c : Coloring n j => estimate W c v w
  have h (i : Fin R) : avg (fun c : Fin R → Coloring n j => f (c i)) = coefficient W j v w := by
    let e := Equiv.funSplitAt i (Coloring n j)
    change avg (fun c => f (e c).1) = _
    rw [avg_equiv e (fun x => f x.1), avg_prod]
    simp only [avg_const, f, estimate_unbiased]
  change avg (fun c : Fin R → Coloring n j => (∑ i, f (c i)) / R) = _
  simp only [avg_div, avg_sum, h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity)

theorem matrixMean_symm {W : Mat n} (h : W.IsSymm) (c : Fin R → Coloring n j)
    (v w : Fin n) : matrixMean W c w v = matrixMean W c v w := by
  unfold matrixMean sampleMean
  congr 1
  exact sum_congr rfl fun i _ => estimate_symm h (c i) v w

end GraphClustering.Path.Color
end
