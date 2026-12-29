module

public import DegreeFit

/-! An explicit mesh for the degree estimator. All but the first weight
are rounded down. The first absorbs the residual so the sum is one.
Rounding the ordered rates down costs at most one mesh interval per gap. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree

variable {ℓ n d m : ℕ} {δ R : ℝ}

def scale (δ R : ℝ) : ℕ := ⌈2 / δ⌉₊ + ⌈R + 1⌉₊ + 1

theorem scale_pos (δ R : ℝ) : 0 < scale δ R := Nat.succ_pos _

theorem scale_spec (hδ : 0 < δ) (hR : δ ≤ R) (hn : 0 < n) :
    1 < (scale δ R : ℝ) ∧ R + 1 < (scale δ R : ℝ) ∧
      1 / ((scale δ R * n : ℕ) : ℝ) ≤ δ / 2 := by
  have hd : R + 1 < (scale δ R : ℝ) := by
    unfold scale
    push_cast
    linarith [Nat.le_ceil (R + 1), Nat.cast_nonneg (α := ℝ) ⌈2 / δ⌉₊]
  have hn' : scale δ R ≤ scale δ R * n := Nat.le_mul_of_pos_right _ hn
  have hu : 2 / δ ≤ (scale δ R : ℝ) := by
    unfold scale
    push_cast
    linarith [Nat.le_ceil (2 / δ), Nat.cast_nonneg (α := ℝ) ⌈R + 1⌉₊]
  refine ⟨by linarith, hd, ?_⟩
  have hv := hu.trans (Nat.cast_le.mpr hn' : (scale δ R : ℝ) ≤ _)
  have := scale_pos δ R
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_le_iff₀ hδ).mp hv]

theorem enlarge {η : Param ℓ} (hδ : 0 < δ) (hη : InBox δ R η) :
    InBox (δ/2) (R+1) η where
  weight i := by linarith [hη.weight i]
  weight_le := hη.weight_le
  total := hη.total
  rate i := by linarith [hη.rate i]
  rate_le i := by linarith [hη.rate_le i]
  gap i j h := by linarith [hη.gap i j h]

variable [NeZero ℓ]

abbrev Tail (ℓ : ℕ) [NeZero ℓ] := {i : Fin ℓ // i ≠ 0}

abbrev Code (ℓ m : ℕ) [NeZero ℓ] := (Tail ℓ → Fin m) × (Fin ℓ → Fin m)

theorem code_card (ℓ m : ℕ) [NeZero ℓ] :
    Fintype.card (Code ℓ m) = m ^ (2 * ℓ - 1) := by
  have hc : Fintype.card (Tail ℓ) = ℓ - 1 := by
    convert Fintype.card_subtype_compl (fun i : Fin ℓ => i = 0) using 1
    rw [Fintype.card_fin, Fintype.card_subtype_eq]
  unfold Code
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, hc, ← pow_add]
  congr 1
  omega

def raw (N : ℕ) (c : Code ℓ m) (i : Fin ℓ) : ℝ :=
  if h : i = 0 then 0 else ((c.1 ⟨i,h⟩).val : ℝ) / N

def point (N : ℕ) (c : Code ℓ m) : Param ℓ :=
  (fun i => if i = 0 then 1 - ∑ j, raw N c j else raw N c i,
   fun i => ((c.2 i).val : ℝ) / N)

theorem point_total (N : ℕ) (c : Code ℓ m) : ∑ i, (point N c).1 i = 1 := by
  rw [← add_sum_erase _ _ (mem_univ 0)]
  have hs : ∑ i ∈ univ.erase 0, (point N c).1 i = ∑ i, raw N c i := by
    rw [← add_sum_erase _ (raw N c) (mem_univ 0), show raw N c 0 = 0 by simp [raw], zero_add]
    exact sum_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [hs]
  simp [point]

private def digit (hn : 0 < n) (x : ℝ) (hx : 0 ≤ x) (hxK : x < (d : ℝ)) :
    Fin (d * n) :=
  ⟨⌊x * n⌋₊, (Nat.floor_lt (by positivity : 0 ≤ x * n)).mpr (by
    rw [Nat.cast_mul]
    exact mul_lt_mul_of_pos_right hxK (by positivity))⟩

private theorem digit_bounds {x : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hxK : x < (d:ℝ)) :
    x - 1 / n ≤ ((digit hn x hx hxK).val:ℝ) / n ∧
      ((digit hn x hx hxK).val:ℝ) / n ≤ x := by
  rw [le_div_iff₀ (by positivity), div_le_iff₀ (by positivity), sub_mul,
    div_mul_cancel₀ _ (by positivity)]
  exact ⟨(sub_le_iff_le_add).mpr (Nat.lt_floor_add_one _).le, Nat.floor_le (by positivity)⟩

private theorem weight_zero {x y : Fin ℓ → ℝ} (hn : 0 < n)
    (hx : ∑ i, x i = 1) (hy : ∑ i, y i = 1)
    (h : ∀ i, i ≠ 0 → y i - 1 / n ≤ x i ∧ x i ≤ y i) :
    y 0 ≤ x 0 ∧ x 0 ≤ y 0 + ℓ / (n:ℝ) := by
  let s := (univ : Finset (Fin ℓ)).erase 0
  have he : x 0 - y 0 = ∑ i ∈ s, (y i - x i) := by
    have hsum : (y 0 - x 0) + ∑ i ∈ s, (y i - x i) = 0 := by
      unfold s
      rw [add_sum_erase _ (fun i => y i - x i) (mem_univ 0), sum_sub_distrib, hy, hx, sub_self]
    linarith
  have hlo : 0 ≤ x 0 - y 0 := he.symm ▸
    sum_nonneg fun i hi => sub_nonneg.mpr (h i (mem_erase.mp hi).1).2
  have hup : x 0 - y 0 ≤ ℓ / (n : ℝ) := by
    rw [he]
    refine (s.sum_le_card_nsmul _ (1 / (n : ℝ)) fun i hi => ?_).trans ?_
    · linarith [(h i (mem_erase.mp hi).1).1]
    · rw [nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have hc : s.card ≤ ℓ := by simpa using s.card_le_univ
      exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  constructor <;> linarith

theorem cover {η : Param ℓ} (hδ : 0 < δ) (hR : δ ≤ R) (hn : 0 < n) (hη : InBox δ R η) :
    let d := scale δ R
    ∃ c : Code ℓ (d * (d * n)), InBox (δ/2) (R+1) (point (d*n) c) ∧
      dist (point (d*n) c) η ≤ (ℓ : ℝ) / n := by
  intro d
  obtain ⟨h1, h2, h3⟩ := scale_spec hδ hR hn
  let N := d*n
  have hd : 0 < d := scale_pos δ R
  have hN : 0 < N := Nat.mul_pos hd hn
  have hnN : n ≤ N := Nat.le_mul_of_pos_left _ hd
  have hstep : 1 / (N:ℝ) ≤ 1 / n :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hnN)
  have hℓ : 1 / (n:ℝ) ≤ ℓ / (n:ℝ) := div_le_div_of_nonneg_right
    (by exact_mod_cast (NeZero.one_le : 1 ≤ ℓ)) (by positivity)
  let c : Code ℓ (d*N) :=
    (fun i => digit hN (η.1 i) (hδ.le.trans (hη.weight i)) ((hη.weight_le i).trans_lt h1),
     fun i => digit hN (η.2 i) (hδ.le.trans (hη.rate i))
       ((hη.rate_le i).trans_lt (by linarith : R < (d : ℝ))))
  let θ := point N c
  have hr (i : Fin ℓ) : η.2 i - 1 / N ≤ θ.2 i ∧ θ.2 i ≤ η.2 i :=
    digit_bounds hN (hδ.le.trans (hη.rate i)) ((hη.rate_le i).trans_lt
      (by linarith : R < (d:ℝ)))
  have hw (i : Fin ℓ) (hi : i ≠ 0) : η.1 i - 1 / N ≤ θ.1 i ∧ θ.1 i ≤ η.1 i := by
    simp only [θ, point, raw, hi, ↓reduceIte]
    exact digit_bounds hN (hδ.le.trans (hη.weight i)) ((hη.weight_le i).trans_lt h1)
  have ht : ∑ i, θ.1 i = 1 := point_total N c
  have h0 := weight_zero hn ht hη.total fun i hi => ⟨by linarith [(hw i hi).1],(hw i hi).2⟩
  have hw' (i : Fin ℓ) : δ/2 ≤ θ.1 i := by
    by_cases hi : i = 0
    · subst i
      linarith [hη.weight 0]
    · linarith [(hw i hi).1, hη.weight i]
  refine ⟨c, ⟨hw', ?_, ht, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    exact (single_le_sum (f := θ.1) (fun j _ => (by linarith [hw' j])) (mem_univ i)).trans_eq ht
  · intro i
    linarith [(hr i).1, hη.rate i]
  · intro i
    linarith [(hr i).2, hη.rate_le i]
  · intro i j hij
    linarith [(hr i).2, (hr j).1, hη.gap i j hij]
  · change dist θ η ≤ _
    rw [Prod.dist_eq, max_le_iff]
    constructor <;> apply (dist_pi_le_iff (by positivity)).mpr <;> intro i <;>
      rw [Real.dist_eq, abs_le]
    · by_cases hi : i = 0
      · subst i
        constructor <;> linarith
      · constructor <;> linarith [(hw i hi).1, (hw i hi).2]
    · constructor <;> linarith [(hr i).1, (hr i).2]

end GraphClustering.NetFit
end
