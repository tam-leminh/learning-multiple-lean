module

public import PathColorCircuit
public import PathColorDPCoupling

/-! Appendix N, Step 7. Exact field gates for selecting the first
accepted binary word. Each test of equality to a fixed word is the
product of the required bit values and their complements. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Cycle.Compute
open scoped Classical
namespace GraphClustering.Path.Color

variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}


def bit (b : Bool) : ℝ := if b then 1 else 0

theorem hot_word (z w : Word j) : hot z w = ∏ i, hot (z i) (w i) := by
  by_cases h : z = w
  · simp [hot,h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [prod_eq_zero (mem_univ i) (by simp [hot, hi])]
  simp [hot, h]

theorem fits_bit_eq {f : Ω → Bool} (h : (fun x => bit (f x)) ∈ S) (a : Bool) :
    Fits S 1 (fun x => hot (f x) a) := by
  cases a
  · exact ((Fits.const S 1).sub (Fits.input h)).congr fun x => by
      cases f x <;> simp [hot, bit]
  · exact ((Fits.input h).mono (b := 1) (by decide)).congr fun x => by
      cases f x <;> simp [hot, bit]

theorem fits_word {z : Ω → Word j} (h : ∀ i, (fun x => bit (z x i)) ∈ S) (w : Word j) :
    Fits S (width j * 2) (fun x => hot (z x) w) := by
  have hh := Fits.prod univ (fun i x => hot (z x i) (w i))
    (fun i _ => fits_bit_eq (h i) (w i))
  rw [card_univ, Fintype.card_fin] at hh
  exact hh.congr fun _ => (hot_word _ _).symm

theorem hot_word_code (z : Word j) (w : Fin (j+1) ⊕ Fin (extra j)) :
    hot z ((wordCode j).symm w) = hot (wordCode j z) w := by
  simp [hot, Equiv.eq_symm_apply]

theorem reject_sum (z : Word j) :
    reject z = ∑ i : Fin (extra j), hot z ((wordCode j).symm (.inr i)) := by
  simp only [hot_word_code, reject]
  cases wordCode j z <;> simp [hot]

theorem firstColor_hot (z : Word j) (d a : Fin (j+1)) :
    hot (firstColor z d) a = hot z ((wordCode j).symm (.inl a)) + reject z * hot d a := by
  rw [hot_word_code, firstColor, reject]
  cases wordCode j z <;> simp [hot] <;> split_ifs <;> simp_all

theorem fits_reject {z : Ω → Word j} (h : ∀ i, (fun x => bit (z x i)) ∈ S) :
    Fits S (extra j * (width j * 2 + 1)) (fun x => reject (z x)) := by
  have hp := Fits.sum_univ _ (fun i : Fin (extra j) =>
    fits_word h ((wordCode j).symm (.inr i)))
  rw [Fintype.card_fin] at hp
  exact hp.congr fun _ => (reject_sum _).symm

def trialCost (L T : ℕ) := T * (L * 2 + (L+1) * (L*2+1) + 2)

theorem fits_draw {z : Ω → Trial j T} (h : ∀ i l, (fun x => bit (z x i l)) ∈ S)
    (hj : j ≤ L) (d a : Fin (j+1)) : Fits S (trialCost L T) (fun x => hot (draw (z x) d) a) := by
  induction T with
  | zero => exact (Fits.const S (hot d a)).mono (Nat.zero_le _)
  | succ T ih =>
    have hw := (width_le j).trans hj
    have he := (extra_le j).trans (Nat.succ_le_succ hj)
    have hz := ih (z := fun x => Fin.tail (z x)) (fun i => h i.succ)
    have h₁ := (fits_word (h 0) ((wordCode j).symm (.inl a))).mono
      (Nat.mul_le_mul_right 2 hw)
    have h₂ := (fits_reject (h 0)).mono
      (Nat.mul_le_mul he (Nat.succ_le_succ (Nat.mul_le_mul_right 2 hw)))
    refine ((h₁.add (h₂.mul hz)).mono ?_).congr ?_
    · unfold trialCost
      exact le_of_eq (by simp only [Nat.succ_eq_add_one]; ring)
    intro x
    rw [draw, firstColor_hot]

def BitInputs (S : Set (Ω → ℝ)) (z : Ω → Bits n L R T) : Prop :=
  ∀ k i v t l, (fun x => bit (z x k i v t l)) ∈ S

theorem bits_draw_inputs {z : Ω → Bits n L R T} (h : BitInputs S z) :
    DrawInputs S (trialCost L T) (fun x => bitDraws (z x)) :=
  fun k i v a => fits_draw (z := fun x => z x k i v) (h k i v) k.isLt 0 a

/-- Field operations alone. The T words at each vertex are supplied
as independent fair bits, and those inputs are counted separately. -/
theorem fitsAll_bit_approximate {d : Ω → Data n} {t : Ω → ℝ} {z : Ω → Bits n L R T}
    (hW : ∀ i j, (fun x => centered (d x) i j) ∈ S)
    (hz : BitInputs S z) (ht : t ∈ S) :
    FitsAll S (approxCost n L R (trialCost L T)) 0
      (fun e : Fin n × Fin n => fun x => approximate (d x) (bitDraws (z x)) (t x) e.1 e.2) :=
  fitsAll_approximate hW (bits_draw_inputs hz) ht

def bitCount (n L R T : ℕ) :=
  ∑ k : Fin L, ∑ _ : Fin R, ∑ _ : Fin n, ∑ _ : Fin T, width (k.val+1)

theorem bitCount_le (n L R T : ℕ) : bitCount n L R T ≤ L * R * n * T * L := by
  calc
    _ ≤ ∑ _ : Fin L, ∑ _ : Fin R, ∑ _ : Fin n, ∑ _ : Fin T, L :=
      sum_le_sum fun k _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
        sum_le_sum fun _ _ => (width_le _).trans k.isLt
    _ = _ := by simp [mul_assoc]

/-- An explicit bijection with flat independent bit inputs. -/
abbrev BitIndex (n L R T : ℕ) :=
  Σ k : Fin L, Fin R × Fin n × Fin T × Fin (width (k.val+1))

def unpackBits (n L R T : ℕ) : (BitIndex n L R T → Bool) ≃ Bits n L R T where
  toFun z k i v t l := z ⟨k,i,v,t,l⟩
  invFun z a := z a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_bitIndex (n L R T : ℕ) : Fintype.card (BitIndex n L R T) = bitCount n L R T := by
  simp [BitIndex, bitCount, Fintype.card_sigma]

theorem card_bits (n L R T : ℕ) : Fintype.card (Bits n L R T) = 2 ^ bitCount n L R T := by
  rw [← Fintype.card_congr (unpackBits ..), Fintype.card_fun, Fintype.card_bool, card_bitIndex]

end GraphClustering.Path.Color
end
