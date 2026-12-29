module

public import Degree
public import ProfileDefs
public import Mathlib.Tactic.FieldSimp

/-! Appendix O, Lean Lemma 19. Constructive inversion of both finite moment systems. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

open Finset

variable {ℓ : ℕ} {δ R : ℝ} {η : Param ℓ}

/-- Applying a list of first-order differences annihilates the corresponding
exponential sequences. Only orders k through k + length are accessed. -/
def eliminate (η : Param ℓ) (a : ℕ → ℝ) : List (Fin ℓ) → ℕ → ℝ
  | [], k => a k
  | i :: s, k => eliminate η a s (k + 1) - η.2 i * eliminate η a s k

theorem eliminate_congr (η : Param ℓ) {a b : ℕ → ℝ} (s : List (Fin ℓ)) (k : ℕ)
    (h : ∀ m, k ≤ m → m ≤ k + s.length → a m = b m) :
    eliminate η a s k = eliminate η b s k := by
  induction s generalizing k with
  | nil => exact h k le_rfl (by simp)
  | cons i s ih =>
    rw [eliminate, eliminate, ih (k+1), ih k] <;>
      intro m hm hm' <;> exact h m (by omega) (by simp only [List.length_cons] at h ⊢; omega)

theorem eliminate_expansion (η : Param ℓ) (b : Fin ℓ → ℝ) (s : List (Fin ℓ)) (k : ℕ) :
    eliminate η (fun m => ∑ j, b j * η.2 j ^ m) s k =
      ∑ j, b j * η.2 j ^ k * (s.map (fun i => η.2 j - η.2 i)).prod := by
  induction s generalizing k with
  | nil => simp [eliminate]
  | cons i s ih =>
    rw [eliminate, ih (k+1), ih k, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [pow_succ, List.map_cons, List.prod_cons]
    ring

def otherRates (i : Fin ℓ) := (univ.erase i).toList

def rateProduct (η : Param ℓ) (i : Fin ℓ) : ℝ :=
  ((otherRates i).map (fun j => η.2 i - η.2 j)).prod

theorem rateProduct_ne (hδ : 0 < δ) (hη : InBox δ R η) (i : Fin ℓ) :
    rateProduct η i ≠ 0 := by
  apply List.prod_ne_zero
  intro h
  obtain ⟨j, hj, hij⟩ := List.mem_map.mp h
  have hji : j ≠ i := by simpa [otherRates] using hj
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · linarith only [hη.gap j i hlt, hδ, hij]
  · linarith only [hη.gap i j hgt, hδ, hij]

theorem eliminate_single (η : Param ℓ) (b : Fin ℓ → ℝ) (i : Fin ℓ) (k : ℕ) :
    eliminate η (fun m => ∑ j, b j * η.2 j ^ m) (otherRates i) k =
      b i * η.2 i ^ k * rateProduct η i := by
  rw [eliminate_expansion, sum_eq_single i]
  · rfl
  · intro j _ hji
    have hz : 0 ∈ (otherRates i).map (fun p => η.2 j - η.2 p) :=
      List.mem_map.mpr ⟨j, by simp [otherRates, hji], sub_self _⟩
    rw [List.prod_eq_zero hz, mul_zero]
  · simp

/-- Vandermonde uniqueness with an arbitrary nonnegative starting order.
The first rate is positive, so shifting the orders does not lose a column. -/
theorem vandermonde_identifiable (hδ : 0 < δ) (hη : InBox δ R η)
    (b c : Fin ℓ → ℝ) (d : ℕ)
    (h : ∀ k, d ≤ k → k < d + ℓ →
      ∑ i, b i * η.2 i ^ k = ∑ i, c i * η.2 i ^ k) : b = c := by
  funext i
  have hi := i.isLt
  have hl : (otherRates i).length = ℓ - 1 := by simp [otherRates]
  have he := eliminate_congr η (a := fun k => ∑ j, b j * η.2 j ^ k)
    (b := fun k => ∑ j, c j * η.2 j ^ k) (otherRates i) d
    (fun k hk hk' => h k hk (by omega))
  rw [eliminate_single, eliminate_single] at he
  exact mul_right_cancel₀ (pow_ne_zero d (hδ.trans_le (hη.rate i)).ne')
    (mul_right_cancel₀ (rateProduct_ne hδ hη i) he)

def momentFactor (η : Param ℓ) (i : Fin ℓ) (d : ℕ) : ℝ :=
  η.1 i * Real.exp (-η.2 i) * η.2 i ^ d * rateProduct η i

theorem momentFactor_ne (hδ : 0 < δ) (hη : InBox δ R η) (i : Fin ℓ) (d : ℕ) :
    momentFactor η i d ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (hδ.trans_le (hη.weight i)).ne'
    (Real.exp_pos _).ne') (pow_ne_zero _ (hδ.trans_le (hη.rate i)).ne'))
    (rateProduct_ne hδ hη i)

/-- Decode the values at each atom from conditional means at successive degrees. -/
def decodeAvg (η : Param ℓ) (d : ℕ) (v : ℕ → ℝ) (i : Fin ℓ) : ℝ :=
  eliminate η (fun k => (k.factorial : ℝ) * mass η k * v k) (otherRates i) d /
    momentFactor η i d

theorem decodeAvg_eq [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (d : ℕ) (u : Fin ℓ → ℝ) (v : ℕ → ℝ)
    (hv : ∀ k, d ≤ k → k < d + ℓ → v k = avg η u k) (i : Fin ℓ) :
    decodeAvg η d v i = u i := by
  have hi := i.isLt
  let b := fun j => η.1 j * Real.exp (-η.2 j) * u j
  have hl : (otherRates i).length = ℓ - 1 := by simp [otherRates]
  unfold decodeAvg
  rw [eliminate_congr η (b := fun k => ∑ j, b j * η.2 j ^ k) (otherRates i) d,
    eliminate_single]
  · apply (div_eq_iff (momentFactor_ne hδ hη i d)).mpr
    unfold b momentFactor
    ring
  · intro k hk hk'
    rw [hv k hk (by omega), avg, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hm := mass_pos hδ hη k
    have hf := Nat.factorial_pos k
    unfold posterior phi b
    field_simp

end GraphClustering.Degree
end
