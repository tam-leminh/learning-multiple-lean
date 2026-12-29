module

public import PathColorDPBits

/-! Appendix N, Step 7. Couple the finite-bit sampler to ideal uniform
colorings by replacing its deterministic fallback by fresh uniform colors.
Permutation invariance identifies the law of the coupled vector. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.Path.Color

variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}


def permWord (e : Equiv.Perm (Fin (j+1))) : Equiv.Perm (Word j) :=
  (wordCode j).trans ((Equiv.sumCongr e (Equiv.refl _)).trans (wordCode j).symm)

theorem perm_first (e : Equiv.Perm (Fin (j+1))) (z : Word j) (a : Fin (j+1)) :
    firstColor (permWord e z) (e a) = e (firstColor z a) := by
  simp only [firstColor, permWord, Equiv.trans_apply, Equiv.apply_symm_apply]
  cases wordCode j z <;> rfl

theorem perm_draw (e : Equiv.Perm (Fin (j+1))) (z : Trial j T) (a : Fin (j+1)) :
    draw (fun i => permWord e (z i)) (e a) = e (draw z a) := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [draw, draw]
    change firstColor _ (draw (fun i => permWord e (Fin.tail z i)) (e a)) = _
    rw [ih, perm_first]

abbrev Joint (n L R T : ℕ) := Bits n L R T × Draws n L R

def coupled (z : Joint n L R T) : Draws n L R :=
  fun k i v => draw (z.1 k i v) (z.2 k i v)

abbrev ColorPerm (n L R : ℕ) :=
  (k : Fin L) → Fin R → Fin n → Equiv.Perm (Fin (k.val+1+1))

def jointPerm (T : ℕ) (e : ColorPerm n L R) : Equiv.Perm (Joint n L R T) :=
  Equiv.prodCongr
    (Equiv.piCongrRight fun k => Equiv.piCongrRight fun i =>
      Equiv.piCongrRight fun v => Equiv.piCongrRight fun _ => permWord (e k i v))
    (Equiv.piCongrRight fun k => Equiv.piCongrRight fun i =>
      Equiv.piCongrRight fun v => e k i v)

theorem coupled_perm (e : ColorPerm n L R) (z : Joint n L R T)
    (k : Fin L) (i : Fin R) (v : Fin n) :
    coupled (jointPerm T e z) k i v = e k i v (coupled z k i v) :=
  perm_draw (e k i v) (z.1 k i v) (z.2 k i v)

theorem coupled_equal_mass (T : ℕ) (a b : Draws n L R) :
    avg (fun z : Joint n L R T => if coupled z = a then 1 else 0) =
    avg (fun z : Joint n L R T => if coupled z = b then 1 else 0) := by
  let e : ColorPerm n L R := fun k i v => Equiv.swap (a k i v) (b k i v)
  have he (k : Fin L) (i : Fin R) (v : Fin n) : e k i v (a k i v) = b k i v :=
    Equiv.swap_apply_left ..
  have hh (z : Joint n L R T) : coupled (jointPerm T e z) = b ↔ coupled z = a := by
    constructor
    · intro h
      funext k i v
      apply (e k i v).injective
      rw [← coupled_perm, h, he]
    · intro h
      funext k i v
      rw [coupled_perm, h, he]
  rw [← avg_equiv (jointPerm T e) (fun z => if coupled z = b then 1 else 0)]
  simp_rw [hh]

theorem avg_eq_uniform {α β : Type} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    [DecidableEq β] (p : α → β)
    (hp : ∀ a b, avg (fun z => if p z = a then 1 else 0) =
      avg (fun z => if p z = b then 1 else 0)) (f : β → ℝ) :
    avg (fun z => f (p z)) = avg f := by
  obtain ⟨a⟩ := ‹Nonempty β›
  let w := avg (fun z => if p z = a then 1 else 0)
  have h (g : β → ℝ) : avg (fun z => g (p z)) = w * ∑ x, g x := by
    have he (z : α) : g (p z) = ∑ x, (if p z = x then (1:ℝ) else 0) * g x := by simp
    simp_rw [he]
    rw [avg_sum, mul_sum]
    exact sum_congr rfl fun x _ => by rw [avg_mul, hp x a]
  have hw := h (fun _ => 1)
  rw [avg_const, sum_const, card_univ, nsmul_eq_mul, mul_one] at hw
  rw [h, avg, eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α := β)),
    mul_right_comm, ← hw, one_mul]

/-- Exact uniform marginal over the original Draws type, with its
dependent palette sizes and shared colors across endpoints. -/
theorem coupled_avg (T : ℕ) (f : Draws n L R → ℝ) :
    avg (fun z : Joint n L R T => f (coupled z)) = avg f := by
  have : Nonempty (Draws n L R) := ⟨fun _ _ _ => 0⟩
  exact avg_eq_uniform coupled (coupled_equal_mass T) f

theorem avg_at_coord {ι : Type} [Fintype ι] [DecidableEq ι] {U : ι → Type}
    [∀ i, Fintype (U i)] [∀ i, Nonempty (U i)] (i : ι) (f : U i → ℝ) :
    avg (fun z : (i : ι) → U i => f (z i)) = avg f := by
  let e := Equiv.piSplitAt i U
  change avg (fun z => f (e z).1) = _
  rw [avg_equiv e (fun z => f z.1), avg_prod]
  simp only [avg_const]

theorem miss_slot (k : Fin L) (i : Fin R) (v : Fin n) (T : ℕ) :
    avg (fun z : Bits n L R T => miss (z k i v)) ≤ (2⁻¹:ℝ)^T := by
  rw [avg_at_coord (U := fun k : Fin L => Fin R → Fin n → Trial (k.val+1) T)
      k (fun z => miss (z i v)),
    avg_at_coord (U := fun _ => Fin n → Trial (k.val+1) T) i (fun z => miss (z v)),
    avg_at_coord (U := fun _ => Trial (k.val+1) T) v miss]
  exact miss_avg _ _

theorem coupled_pointwise (z : Joint n L R T) :
    (if bitDraws z.1 ≠ coupled z then 1 else 0) ≤ ∑ k, ∑ i, ∑ v, miss (z.1 k i v) := by
  split
  next h =>
    obtain ⟨k,hk⟩ := Function.ne_iff.mp h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
    obtain ⟨v,hv⟩ := Function.ne_iff.mp hi
    have hh := draw_ne (z.1 k i v) 0 (z.2 k i v) hv
    rw [← hh]
    exact le_trans (single_le_sum (f := fun v => miss (z.1 k i v))
      (fun _ _ => miss_nonneg _) (mem_univ v)) <|
      le_trans (single_le_sum (f := fun i => ∑ v, miss (z.1 k i v))
        (fun _ _ => sum_nonneg fun _ _ => miss_nonneg _) (mem_univ i))
      (single_le_sum (f := fun k => ∑ i, ∑ v, miss (z.1 k i v))
        (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => miss_nonneg _) (mem_univ k))
  next =>
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => miss_nonneg _

def bitError (n L R T : ℕ) : ℝ := n * (L:ℝ) * R / 2^T

theorem coupled_disagreement (n L R T : ℕ) :
    avg (fun z : Joint n L R T => if bitDraws z.1 ≠ coupled z then 1 else 0) ≤
      bitError n L R T := by
  have : Nonempty (Draws n L R) := ⟨fun _ _ _ => 0⟩
  refine (avg_mono (coupled_pointwise (n := n) (L := L) (R := R) (T := T))).trans ?_
  rw [avg_prod]
  simp only [avg_const, avg_sum]
  calc
    _ ≤ ∑ _ : Fin L, ∑ _ : Fin R, ∑ _ : Fin n, (2⁻¹:ℝ)^T :=
      sum_le_sum fun k _ => sum_le_sum fun i _ => sum_le_sum fun v _ => miss_slot k i v T
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, bitError, inv_pow,
        div_eq_mul_inv]
      ring

theorem bitDraws_test (T : ℕ) (f : Draws n L R → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    |avg (fun z : Bits n L R T => f (bitDraws z)) - avg f| ≤ bitError n L R T := by
  have : Nonempty (Draws n L R) := ⟨fun _ _ _ => 0⟩
  have ha : avg (fun z : Bits n L R T => f (bitDraws z)) =
      avg (fun z : Joint n L R T => f (bitDraws z.1)) := by
    rw [avg_prod]
    simp only [avg_const]
  let A := fun z : Joint n L R T => f (bitDraws z.1)
  let B := fun z : Joint n L R T => f (coupled z)
  let D := fun z : Joint n L R T => if bitDraws z.1 ≠ coupled z then (1:ℝ) else 0
  have h (z) : |A z - B z| ≤ D z := by
    unfold A B D
    by_cases hz : bitDraws z.1 = coupled z
    · simp [hz]
    rw [ite_eq_left hz]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hf _).1).trans (hf _).2,
      (sub_le_self _ (hf _).1).trans (hf _).2⟩
  rw [ha, ← coupled_avg T f]
  change |avg A - avg B| ≤ _
  refine (abs_sub_le_iff.mpr ?_).trans (coupled_disagreement n L R T)
  rw [← avg_sub, ← avg_sub]
  exact ⟨avg_mono (fun z => (abs_sub_le_iff.mp (h z)).1),
    avg_mono (fun z => (abs_sub_le_iff.mp (h z)).2)⟩

/-- Total variation estimate simultaneously valid for every event of
the full array of colors. The marginal law of the Boolean words is uniform. -/
theorem bitDraws_tv (T : ℕ) (E : Set (Draws n L R)) :
    |avg (fun z : Bits n L R T => if bitDraws z ∈ E then 1 else 0) -
      avg (fun C : Draws n L R => if C ∈ E then 1 else 0)| ≤ bitError n L R T :=
  bitDraws_test T (fun C => if C ∈ E then 1 else 0) (fun _ => by split <;> norm_num)

end GraphClustering.Path.Color
end
