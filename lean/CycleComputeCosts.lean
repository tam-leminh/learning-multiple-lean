module

public import CycleComputeReciprocal

/-! Lemma 31. Polynomial bounds for the matrix recurrence and the finite tables of coefficients in the exact real arithmetic model. -/

@[expose] public section
noncomputable section
open Finset Matrix
open scoped Classical
namespace GraphClustering.Cycle.Compute

variable {Ω : Type} {S : Set (Ω → ℝ)} {B : ℕ}


theorem add_cost (hB : 10 ≤ B) (e : ℕ) : B^e + B^e + 1 ≤ B^(e+1) := by
  calc
    _ ≤ B^e * 3 := by have := Nat.one_le_pow e B (by omega); omega
    _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_left _ (by omega)

theorem Fits.product_cost {f g : Ω → ℝ} {e : ℕ} (hf : Fits S (B^e) f)
    (hg : Fits S (B^e) g) (hB : 10 ≤ B) :
    Fits S (B^(e+1)) (fun x => f x * g x) := (hf.mul hg).mono (add_cost hB e)

theorem Fits.scale_cost {f : Ω → ℝ} {e : ℕ} (hf : Fits S (B^e) f)
    (hB : 10 ≤ B) (a : ℝ) :
    Fits S (B^(e+1)) (fun x => a * f x) :=
  ((Fits.const S a).mono (Nat.zero_le _)).product_cost hf hB

theorem fits_weighted {α : Type} (s : Finset α) (w : α → ℝ) (F : α → Ω → ℝ)
    {e d : ℕ} (hB : 10 ≤ B) (hc : s.card ≤ B^d) (h : ∀ i ∈ s, Fits S (B^e) (F i)) :
    Fits S (B^(e+1+d)) (fun x => ∑ i ∈ s, w i * F i x) := by
  have hh := Fits.sum s (fun i x => w i * F i x)
    (fun i hi => (Fits.const S (w i)).mul (h i hi))
  refine hh.mono ?_
  rw [pow_add, mul_comm (B^(e+1))]
  refine Nat.mul_le_mul hc ?_
  have h₁ := Nat.one_le_pow e B (by omega)
  have h₂ := add_cost hB e
  omega

theorem fits_weighted_one {α : Type} (s : Finset α) (w : α → ℝ) (F : α → Ω → ℝ)
    {e : ℕ} (hB : 10 ≤ B) (hc : s.card ≤ B) (h : ∀ i ∈ s, Fits S (B^e) (F i)) :
    Fits S (B^(e+2)) (fun x => ∑ i ∈ s, w i * F i x) :=
  fits_weighted s w F (d := 1) hB (by simpa using hc) h

theorem trace_cost_le {b k d : ℕ} (hB : 10 ≤ B) (hb : b ≤ B^3) (hk : k ≤ B) (hd : d ≤ B) :
    traceCost b k d ≤ B^6 := by
  have h₁ : d^2 * (2*d) ≤ 2 * B^3 := by
    calc
      _ ≤ B^2 * (2*B) := Nat.mul_le_mul (Nat.pow_le_pow_left hd _) (Nat.mul_le_mul_left _ hd)
      _ = _ := by ring
  have h₂ : (k+1)*(d+2) ≤ 4 * B^3 := by
    calc
      _ ≤ (2*B)*(2*B) := Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * B^2 := by ring
      _ ≤ 4 * B^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  have h₃ : d^2 * (2*d) + (k+1)*(d+2) + 1 ≤ 7 * B^3 := by
    have := Nat.one_le_pow 3 B (by omega)
    omega
  calc
    _ ≤ B^2 * B^3 + B * (7 * B^3) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_left hd _) hb) (Nat.mul_le_mul hk h₃)
    _ = B^5 + 7*B^4 := by ring
    _ ≤ B^5 * 8 := by have := Nat.pow_le_pow_right (n := B) (by omega) (show 4 ≤ 5 by decide); omega
    _ ≤ B^6 := by rw [pow_succ B 5]; exact Nat.mul_le_mul_left _ (by omega)

variable {α : Type} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
theorem fits_matrix_product (A D : Ω → Matrix α α ℝ) (hB : 10 ≤ B)
    (hα : Fintype.card α ≤ B)
    (hA : ∀ i j, Fits S B (fun x => A x i j)) (hD : ∀ i j, Fits S B (fun x => D x i j))
    (i j : α) : Fits S (B^3) (fun x => (A x * D x) i j) := by
  have hh := Fits.sum_univ (fun l x => A x i l * D x l j) fun l => (hA i l).mul (hD l j)
  refine hh.mono ?_
  rw [pow_succ' B 2]
  refine Nat.mul_le_mul hα ?_
  calc
    _ ≤ B * 4 := by omega
    _ ≤ _ := by rw [pow_two]; exact Nat.mul_le_mul_left _ (by omega)

theorem fits_numerator (A : Ω → Matrix α α ℝ)
    (hB : 10 ≤ B) (hα : Fintype.card α ≤ B) (hA : ∀ i j, Fits S (B^3) (fun x => A x i j))
    (k : ℕ) (hk : k ≤ B) :
    Fits S (B^6) (fun x => PowerSeries.coeff k (numerator (A x))) := by
  refine (fits_traceRec A (-1) (fun x n => PowerSeries.coeff n (numerator (A x))) hA
    (fun _ => coeff_integrate_zero _) ?_ k).mono (trace_cost_le hB le_rfl hk hα)
  intro x n
  rw [numerator, coeff_integrate_succ, smul_eq_mul]
  simp only [map_neg, coeff_traces, neg_mul, sum_neg_distrib]
  ring

theorem fits_mg (K Q : Ω → Matrix α α ℝ)
    (hK : ∀ x, (K x).IsSymm) (hQ : ∀ x, (Q x).IsSymm) (hB : 10 ≤ B)
    (hα : Fintype.card α ≤ B)
    (hA : ∀ i j, Fits S B (fun x => K x i j)) (hD : ∀ i j, Fits S B (fun x => Q x i j))
    (k : ℕ) (hk : k ≤ B) : Fits S (B^6) (fun x => mg (K x) (Q x) k) :=
  (fits_traceRec (fun x => K x * Q x) 2⁻¹ (fun x => mg (K x) (Q x))
    (fits_matrix_product K Q hB hα hA hD)
    (fun _ => mg_zero ..) (fun x => mg_trace _ (hK x) _ (hQ x)) k).mono
      (trace_cost_le hB le_rfl hk hα)

end GraphClustering.Cycle.Compute
end
