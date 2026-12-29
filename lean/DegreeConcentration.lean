module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
Appendix N, Lean Lemma 17(i), Step 2. A bounded-differences inequality for finite
independent coordinates. Each coordinate contributes its probability of
departing from a baseline value. This keeps the variance bound proportional
to the expected number of edges even for a sparse graph.
-/

@[expose] public section
open Finset Function Real

namespace GraphClustering

variable {ι X : Type*} [Fintype X]

/-- Expand around the baseline rather than around the mean. The quadratic
remainder vanishes on the baseline and otherwise costs at most s² d². -/
private theorem one_coordinate_mgf {w : X → ℝ} (hw : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1)
    (a : X) {p : ℝ} (hp : 1 - w a ≤ p) {f : X → ℝ} {d s : ℝ}
    (hf : ∀ y, |f y - f a| ≤ d) (hsd : |s| * d ≤ 1) :
    ∑ y, w y * exp (s * f y) ≤ exp (s * (∑ y, w y * f y) + s ^ 2 * d ^ 2 * p) := by
  classical
  let v := s ^ 2 * d ^ 2
  let z (y : X) := s * (f y - f a)
  have hv : 0 ≤ v := by unfold v; positivity
  have hpt (y : X) :
      w y * exp (z y) ≤ w y + (s * (w y * f y) - w y * (s * f a)) +
        (w y * v - if y = a then w y * v else 0) := by
    by_cases hy : y = a
    · subst y
      simp [z]
      linarith
    rw [ite_eq_right hy]
    have hz : |z y| ≤ |s| * d := by
      unfold z
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hf y) (abs_nonneg _)
    have hz2 : z y ^ 2 ≤ v := by
      simpa [v, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hz 2
    have hex : exp (z y) - 1 - z y ≤ v :=
      (le_abs_self _).trans ((Real.abs_exp_sub_one_sub_id_le (hz.trans hsd)).trans hz2)
    have := mul_le_mul_of_nonneg_left hex (hw y)
    unfold z at *
    linarith
  have hsum := sum_le_sum (s := univ) fun y _ => hpt y
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, sum_sub_distrib,
    ← mul_sum, ← sum_mul, ← sum_mul, Fintype.sum_ite_eq', h1] at hsum
  calc
    _ = (∑ y, w y * exp (z y)) * exp (s * f a) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro y _
      rw [mul_assoc, ← exp_add]
      congr 2
      unfold z
      ring
    _ ≤ exp (s * (∑ y, w y * f y) + v * p - s * f a) * exp (s * f a) := by
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      apply le_trans _ (add_one_le_exp _)
      linarith only [hsum, mul_le_mul_of_nonneg_left hp hv]
    _ = _ := by rw [← exp_add, sub_add_cancel]

variable [Fintype ι] [DecidableEq ι] {w : ι → X → ℝ}

/-- Independent normalized weights define a probability mass function. -/
theorem product_total (h1 : ∀ i, ∑ y, w i y = 1) :
    ∑ x : ι → X, ∏ i, w i (x i) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ => X) w]
  simp [h1]

/-- Resampling one coordinate independently preserves the product law. -/
private theorem average_coordinate (h1 : ∀ i, ∑ y, w i y = 1) (i : ι) (H : (ι → X) → ℝ) :
    ∑ x, (∏ j, w j (x j)) * (∑ y, w i y * H (update x i y)) =
    ∑ x, (∏ j, w j (x j)) * H x := by
  let swapAt (z : (ι → X) × X) := (update z.1 i z.2, z.1 i)
  have hinv : Involutive swapAt := by
    rintro ⟨x, y⟩
    simp [swapAt]
  let W (x : ι → X) := ∏ j, w j (x j)
  have hweight (x : ι → X) (y : X) : W x * w i y = W (update x i y) * w i (x i) := by
    unfold W
    rw [← mul_prod_erase univ (fun j => w j (x j)) (mem_univ i),
      ← mul_prod_erase univ (fun j => w j ((update x i y) j)) (mem_univ i), update_self]
    have heq : ∏ j ∈ univ.erase i, w j ((update x i y) j) = ∏ j ∈ univ.erase i, w j (x j) := by
      apply prod_congr rfl
      intro j hj
      rw [update_of_ne (mem_erase.mp hj).1]
    rw [heq]
    ring
  let F (z : (ι → X) × X) := W z.1 * (w i z.2 * H (update z.1 i z.2))
  let G (z : (ι → X) × X) := W z.1 * (w i z.2 * H z.1)
  have hg := Fintype.sum_equiv (hinv.toPerm swapAt) F G (by
    rintro ⟨x, y⟩
    change W x * (w i y * H (update x i y)) = W (update x i y) * (w i (x i) * H (update x i y))
    rw [← mul_assoc, ← mul_assoc, hweight])
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hg
  simp only [F, G, ← mul_sum, ← sum_mul, h1, one_mul] at hg
  exact hg

variable {p : ι → ℝ} {s d : ℝ} {H : (ι → X) → ℝ}

/-- Remove one active coordinate at a time by averaging it. The same
bounded-differences condition holds for each successive average. -/
private theorem finite_raw_mgf (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (a : ι → X) (hp : ∀ i, 1 - w i (a i) ≤ p i)
    (hsd : |s| * d ≤ 1) (S : Finset ι) (H : (ι → X) → ℝ)
    (hdep : ∀ x y, (∀ i ∈ S, x i = y i) → H x = H y)
    (hH : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |H x - H y| ≤ d) :
    ∑ x, (∏ i, w i (x i)) * exp (s * H x) ≤
      exp (s * (∑ x, (∏ i, w i (x i)) * H x) + s ^ 2 * d ^ 2 * ∑ i ∈ S, p i) := by
  induction S using Finset.induction_on generalizing H with
  | empty =>
    have hc : H = fun _ => H a := funext fun x => hdep x a (by simp)
    rw [hc, ← sum_mul, ← sum_mul, product_total h1]
    simp
  | @insert i S hi ih =>
    let G (x : ι → X) := ∑ z, w i z * H (update x i z)
    have hGdep : ∀ x y, (∀ j ∈ S, x j = y j) → G x = G y := by
      intro x y hxy
      apply sum_congr rfl
      intro z _
      apply congrArg (w i z * ·)
      apply hdep
      intro j hj
      by_cases he : j = i
      · subst j; rw [update_self, update_self]
      rw [update_of_ne he, update_of_ne he]
      exact hxy j ((mem_insert.mp hj).resolve_left he)
    have hG : ∀ k x y, (∀ j, j ≠ k → x j = y j) → |G x - G y| ≤ d := by
      intro k x y hxy
      unfold G
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ z, w i z * d := by
          apply sum_le_sum
          intro z _
          rw [← mul_sub, abs_mul, abs_of_nonneg (hw i z)]
          apply mul_le_mul_of_nonneg_left _ (hw i z)
          apply hH k
          intro j hj
          simp only [update_apply, hxy j hj]
        _ = d := by rw [← sum_mul, h1, one_mul]
    have hstep (x : ι → X) :
        ∑ y, w i y * exp (s * H (update x i y)) ≤ exp (s * G x + s ^ 2 * d ^ 2 * p i) := by
      refine one_coordinate_mgf (hw i) (h1 i) (a i) (hp i)
        (f := fun y => H (update x i y)) ?_ hsd
      intro y
      apply hH i
      intro j hj
      rw [update_of_ne hj, update_of_ne hj]
    have hmean : ∑ x, (∏ j, w j (x j)) * G x = ∑ x, (∏ j, w j (x j)) * H x :=
      average_coordinate h1 i H
    calc
      _ = ∑ x, (∏ j, w j (x j)) * (∑ y, w i y * exp (s * H (update x i y))) :=
        (average_coordinate h1 i (fun x => exp (s * H x))).symm
      _ ≤ (∑ x, (∏ j, w j (x j)) * exp (s * G x)) * exp (s ^ 2 * d ^ 2 * p i) := by
        rw [sum_mul]
        apply sum_le_sum
        intro x _
        rw [mul_assoc, ← exp_add]
        exact mul_le_mul_of_nonneg_left (hstep x) (prod_nonneg fun j _ => hw j _)
      _ ≤ _ := by
        apply le_trans (mul_le_mul_of_nonneg_right (ih G hGdep hG) (exp_pos _).le)
        rw [← exp_add, hmean, sum_insert hi]
        exact le_of_eq (congrArg exp (by ring))

/-- Exponential moment of a bounded-differences statistic of independent
finite variables. Each p i bounds the probability that coordinate i differs
from its designated baseline. -/
theorem finite_mgf (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (a : ι → X) (hp : ∀ i, 1 - w i (a i) ≤ p i)
    (hH : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |H x - H y| ≤ d) (hsd : |s| * d ≤ 1) :
    let m := ∑ x : ι → X, (∏ i, w i (x i)) * H x
    ∑ x : ι → X, (∏ i, w i (x i)) * exp (s * (H x - m)) ≤
      exp (s ^ 2 * d ^ 2 * ∑ i, p i) := by
  intro m
  have h := finite_raw_mgf hw h1 a hp hsd univ H
    (fun _ _ hxy => congrArg H (funext fun i => hxy i (mem_univ _))) hH
  calc
    _ = (∑ x, (∏ i, w i (x i)) * exp (s * H x)) * exp (-(s * m)) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sub, sub_eq_add_neg, exp_add, mul_assoc]
    _ ≤ _ := by
      apply le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)
      rw [← exp_add]
      unfold m
      exact le_of_eq (congrArg exp (by ring))

/-- Two-sided concentration for a finite product. The nonnegative tilt s
can be chosen after bounding the total activity ∑ i, p i. -/
theorem finite_tail (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (a : ι → X) (hp : ∀ i, 1 - w i (a i) ≤ p i) (hd : 0 ≤ d)
    (hH : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |H x - H y| ≤ d)
    (hs : 0 ≤ s) (hsd : s * d ≤ 1) (t : ℝ) :
    let m := ∑ x : ι → X, (∏ i, w i (x i)) * H x
    ∑ x : ι → X, (∏ i, w i (x i)) * (if t < |H x - m| then 1 else 0) ≤
      2 * exp (s ^ 2 * d ^ 2 * (∑ i, p i) - s * t) := by
  intro m
  have hpos : |s| * d ≤ 1 := (mul_le_mul_of_nonneg_right (abs_of_nonneg hs).le hd).trans hsd
  have hneg : |-s| * d ≤ 1 := by rw [abs_neg]; exact hpos
  have hup := finite_mgf hw h1 a hp hH hpos
  have hdn := finite_mgf hw h1 a hp hH hneg
  simp only [neg_sq] at hdn
  let R := s ^ 2 * d ^ 2 * ∑ i, p i
  rw [exp_sub, ← mul_div_assoc, le_div_iff₀ (exp_pos (s * t)), sum_mul]
  calc
    _ ≤ ∑ x : ι → X, (∏ i, w i (x i)) *
        (exp (s * (H x - m)) + exp (-s * (H x - m))) := by
      apply sum_le_sum
      intro x _
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => hw i _)
      split_ifs with ht
      · rw [one_mul]
        rcases lt_abs.mp ht with ht | ht
        · exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hs)).trans
            (le_add_of_nonneg_right (exp_pos _).le)
        · apply le_trans _ (le_add_of_nonneg_left (exp_pos _).le)
          rw [neg_mul, ← mul_neg]
          exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.le hs)
      · rw [zero_mul]
        exact add_nonneg (exp_pos _).le (exp_pos _).le
    _ ≤ exp R + exp R := by
      simp only [mul_add, sum_add_distrib]
      exact add_le_add hup hdn
    _ = _ := by rw [two_mul]

/-- The sub-Gaussian range of the preceding inequality. For a statistic on n
vertices with d² ∑ p ≤ V/n and d ≤ 2V/n, this gives (34) with c = 1/(4V). -/
theorem finite_tail_opt (hw : ∀ i x, 0 ≤ w i x) (h1 : ∀ i, ∑ x, w i x = 1)
    (a : ι → X) (hp : ∀ i, 1 - w i (a i) ≤ p i) (hd : 0 ≤ d)
    (hH : ∀ i x y, (∀ j, j ≠ i → x j = y j) → |H x - H y| ≤ d)
    {n : ℕ} {V t : ℝ} (hn : 0 < n) (hv : 0 < V) (hvar : d ^ 2 * (∑ i, p i) ≤ V / n)
    (hd' : d ≤ 2 * V / n) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let m := ∑ x : ι → X, (∏ i, w i (x i)) * H x
    ∑ x : ι → X, (∏ i, w i (x i)) * (if t < |H x - m| then 1 else 0) ≤
      2 * exp (-(n * t ^ 2) / (4 * V)) := by
  let s := n * t / (2 * V)
  have hs : 0 ≤ s := by unfold s; positivity
  have hsd : s * d ≤ 1 := by
    calc
      _ ≤ s * (2 * V / n) := mul_le_mul_of_nonneg_left hd' hs
      _ = t := by unfold s; field_simp
      _ ≤ 1 := ht1
  apply (finite_tail hw h1 a hp hd hH hs hsd t).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  calc
    _ ≤ s ^ 2 * (V / n) - s * t := by
      rw [mul_assoc]
      exact sub_le_sub (mul_le_mul_of_nonneg_left hvar (sq_nonneg s)) le_rfl
    _ = _ := by unfold s; field_simp; ring

end GraphClustering
