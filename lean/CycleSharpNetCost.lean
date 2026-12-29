module

public import CycleSharpNetBase
public import CycleSharpChain

/-! Appendix P. Sharp component costs split across slots with one
extra quarter power per long loop. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag

open Matrix Finset

private theorem sharp_path_product (d : ℕ) (M P : ℝ) :
    (∏ i : Fin (d+1), (if i = 0 then M else P) *
      (if i = Fin.last d then M else P)) = M^2 * P^(2*d) := by
  rw [prod_mul_distrib, Fin.prod_univ_succ,
    Fin.prod_univ_castSucc (fun i => if i = Fin.last d then M else P)]
  simp only [ite_true, Fin.succ_ne_zero, Fin.castSucc_ne_last, ite_false,
    prod_const, card_univ, Fintype.card_fin, mul_comm 2 d, pow_mul]
  ring

private theorem sharp_path_power {n : ℝ} (hn : 0 < n) (d : ℕ) (D L : ℝ) :
    (D * L * n ^ (-(1:ℝ)/8))^2 * (D * n ^ ((1:ℝ)/8))^(2*d) =
      (D^2)^(d+1) * L^2 * n ^ ((((d+1:ℕ) : ℝ)-2)/4) := by
  rw [mul_pow, mul_pow, mul_pow,
    ← Real.rpow_mul_natCast hn.le, ← Real.rpow_mul_natCast hn.le,
    mul_mul_mul_comm, ← Real.rpow_add hn, ← pow_mul, Nat.mul_add, Nat.mul_one, pow_add]
  push_cast
  ring_nf

private theorem sharp_loop_power {n : ℝ} (hn : 0 < n) (s : ℕ) (D : ℝ) :
    n^((1:ℝ)/4) * (D * n ^ ((1:ℝ)/8) * (D * n ^ ((1:ℝ)/8)))^s =
      (D^2)^s * n ^ (1+((s:ℝ)-3)/4) := by
  rw [← sq, ← pow_mul, mul_pow, ← Real.rpow_mul_natCast hn.le,
    mul_left_comm, ← Real.rpow_add hn, ← pow_mul]
  push_cast
  ring_nf

private theorem sharp_half_product (z : ℝ) :
    |z|^((1:ℝ)/2) * |z|^((1:ℝ)/2) = |z| := by
  rw [← sq, ← Real.rpow_mul_natCast (abs_nonneg z)]
  norm_num

private theorem sharp_quarter_product {n : ℝ} (hn : 0 < n) :
    (n^((1:ℝ)/4) * n^((1:ℝ)/4))^2 = n := by
  rw [← sq, ← pow_mul, ← Real.rpow_mul_natCast hn.le]
  norm_num

open scoped Classical

variable {α τ ι : Type*} [DecidableEq α] [Fintype ι] {m f : α → α}

/-- Two slots share each internal quadratic, four share each short loop.
A longer path has precisely two endpoint costs, with every other slot
charged the same cost as on a long loop. -/
theorem sharpCost_eq_prod (p : Pieces m f) (t : α → τ) (H : τ → Matrix ι ι ℝ)
    (X : τ → ι → ℝ) (c : p.C) (D L : ℝ)
    (hmi : Function.Involutive m) (hfi : Function.Involutive f)
    (hm : ∀ a, t (m a) = t a) (hf : ∀ a, f a ≠ a → t (f a) ≠ t a)
    (hn : 0 < Fintype.card ι) :
    sharpCost (p.loop c) (p.len c+1) (D^2) L (Fintype.card ι)
      (X (t (p.slots ⟨c,0,false⟩)) ⬝ᵥ
        (H (t (p.slots ⟨c,0,false⟩)) *ᵥ X (t (p.slots ⟨c,0,false⟩)))) =
      (if p.long c ∧ p.loop c = true then (Fintype.card ι : ℝ)^((1:ℝ)/4) else 1) *
      ∏ i : Fin (p.len c+1),
        (sharpSlot t m f H X D L (p.slots ⟨c,i,false⟩) *
          sharpSlot t m f H X D L (p.slots ⟨c,i,true⟩)) := by
  have hn' : (0:ℝ) < Fintype.card ι := by exact_mod_cast hn
  classical
  have hif (i : Fin (p.len c+1)) (b : Bool) (x y : ℝ) :
      (if f (m (p.slots ⟨c,i,b⟩)) ≠ m (f (p.slots ⟨c,i,b⟩)) then x else y) =
        if p.long c then x else y := by
    split_ifs with h h' h''
    · rfl
    · exact False.elim (h' ((p.long_iff_break hmi hfi c i b).mpr h))
    · exact False.elim (h ((p.long_iff_break hmi hfi c i b).mp h''))
    · rfl
  simp only [sharpSlot, hif, p.entry_fixed_iff hfi, p.exit_fixed_iff]
  cases hl : p.loop c
  · by_cases hd : p.len c = 0
    · have hshort : ¬p.long c := by simp [Pieces.long,hl,hd]
      have hi : Fin.last (p.len c) = 0 := Fin.ext (by rw [Fin.val_zero, Fin.val_last, hd])
      rw [prod_eq_single 0]
      · simp only [sharpCost, hd, Bool.false_eq_true, ite_false, ite_true, hshort, hi,
          and_self, one_mul, ← p.mate, hm, sharp_half_product]
      · intro i _ hne
        exact False.elim (hne (Fin.ext (by rw [Fin.val_zero]; omega)))
      · simp
    · have hlong : p.long c := by simp [Pieces.long,hl]; omega
      have hne : p.len c + 1 ≠ 1 := by omega
      simp only [sharpCost, Bool.false_eq_true, ite_false, ite_true, hlong, hne, true_and, one_mul]
      rw [sharp_path_product, sharp_path_power hn']
  · have hpos := p.loop_pos t hm hf c hl
    by_cases hd : p.len c + 1 = 2
    · have hshort : ¬p.long c := by simp [Pieces.long,hl]; omega
      simp only [sharpCost, hshort, ite_false, ite_true, Bool.true_eq_false, false_and,
        prod_const, card_univ, Fintype.card_fin, hd, one_mul, sharp_quarter_product hn']
    · have hlong : p.long c := by simp [Pieces.long,hl]; omega
      simp only [sharpCost, hlong, ite_false, ite_true, Bool.true_eq_false, false_and,
        prod_const, card_univ, Fintype.card_fin, hd, and_self, sharp_loop_power hn']

theorem sharpCost_mono_sq (loop : Bool) (s : ℕ) {D L n z : ℝ} (hn : 0 < n)
    (hD : 1 ≤ D) : sharpCost loop s D L n z ≤ sharpCost loop s (D^2) L n z := by
  have hd : D ≤ D^2 := by nlinarith
  have hd0 := zero_le_one.trans hD
  unfold sharpCost
  split_ifs <;> first | exact le_rfl | gcongr

end GraphClustering.Cycle.Diag
end
