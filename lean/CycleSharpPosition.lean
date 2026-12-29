module
public import CycleSharpSlot
public import CycleSharpNetBase

/-! Combine row and column factors and simplify the excess-length exponent. -/
@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset
open scoped Classical

variable {C n m L : ℝ}

theorem sharp_exponent (hC : 1 ≤ C) (hn : 0 < n) (hm : 0 < m)
    (hu : m ≤ C*n) (hL : 1 ≤ L) {p r a b e : ℕ}
    (he : e + r + 3*(a+b) = 2*p) :
    (n^((a:ℝ)/4) * m^((b:ℝ)/4)) *
      (costConstant C ^ p * (L^(2*r) * n^(-(p:ℝ)/2-r/4))) ≤
      (C * costConstant C)^p * (L^(2*r) * n^(-((p:ℝ)+r)/3-e/12)) := by
  have hc := zero_lt_one.trans_le hC
  have hl := zero_le_one.trans hL
  have hj := zero_le_one.trans (costConstant_ge_one hC)
  have hb : m^((b:ℝ)/4) ≤ C^p * n^((b:ℝ)/4) := by
    refine (Real.rpow_le_rpow hm.le hu (by positivity : (0:ℝ) ≤ b/4)).trans ?_
    rw [Real.mul_rpow hc.le hn.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hC
    have : (b:ℝ) ≤ 4*p := by exact_mod_cast (show b ≤ 4*p by omega)
    linarith
  have hh : (a:ℝ)/4+b/4+(-(p:ℝ)/2-r/4) = -((p:ℝ)+r)/3-e/12 := by
    have h : (e:ℝ) + r + 3*((a:ℝ)+b) = 2*p := by exact_mod_cast he
    linarith
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ n^((a:ℝ)/4) by positivity)) (by positivity)).trans_eq ?_
  rw [mul_pow, ← hh, Real.rpow_add hn, Real.rpow_add hn]
  ring

variable {τ ι κ : Type*} [DecidableEq τ] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] {M : ℕ}

omit [DecidableEq τ] [DecidableEq ι] in
private theorem sharp_index_nonneg {α : Type*} [DecidableEq α]
    (t : α → τ) (m f : α → α) (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ)
    (hC : 1 ≤ C) (hL : 1 ≤ L) (a : α) :
    0 ≤ sharpSlot t m f H X C L a := by
  have hc := zero_le_one.trans hC
  have hl := zero_le_one.trans hL
  unfold sharpSlot
  split_ifs <;> positivity

def sharpPosition (A : τ → Coordinate ι κ) (k : τ → Order M) (f : Pts k → Pts k)
    (C L : ℝ) (a : Pts k) : ℝ :=
  (if f a = a then Real.sqrt (A a.1).ν else cycleScale ι κ ^ (-(1:ℝ)/2)) *
    sharpSlot Sigma.fst (mate k false) f (fun i => (A i).H) (fun i => (A i).X) C L a *
    sharpSlot Sigma.fst (mate k true) f (fun _ => (1 : Matrix κ κ ℝ))
      (fun i => (A i).U) C L a

omit [DecidableEq ι] in
theorem sharp_position_nonneg (hC : 1 ≤ C) (hL : 1 ≤ L)
    (A : τ → Coordinate ι κ) (k : τ → Order M) (f : Pts k → Pts k) (a : Pts k) :
    0 ≤ sharpPosition A k f C L a := by
  exact mul_nonneg (mul_nonneg (by unfold cycleScale; split <;> positivity)
    (sharp_index_nonneg _ _ _ _ _ hC hL a)) (sharp_index_nonneg _ _ _ _ _ hC hL a)

theorem sharp_position_le (hC : 1 ≤ C) (hL : 1 ≤ L)
    (hn : 0 < (Fintype.card ι : ℝ)) (hm : 0 < (Fintype.card κ : ℝ))
    (ha : Aspect ι κ C) (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i))
    (hu : ∀ i, Real.sqrt ((A i).U ⬝ᵥ (A i).U) = 1)
    (k : τ → Order M) (f : Pts k → Pts k) (a : Pts k) :
    sharpPosition A k f C L a ≤ Real.sqrt (max 1 |(A a.1).level|) *
      (sharpIncidence k f (C^4) L (Fintype.card ι) false a *
        sharpIncidence k f (C^4) L (Fintype.card ι) true a) := by
  by_cases hf : f a = a
  · simp only [sharpPosition, sharpSlot, sharpIncidence, Break, hf, ite_true]
    exact sharp_fixed_slot hC hL hn hm ha (hA a.1) (hu a.1) _ _
  · have h₀ := sharp_position_nonneg hC hL A k f a
    refine (le_mul_of_one_le_left h₀ (Real.one_le_sqrt.mpr (le_max_left 1 |(A a.1).level|))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    simp only [sharpPosition, sharpSlot, sharpIncidence, Break, hf, ite_false]
    exact sharp_moved_slot hC hn hm ha.lower _ _

end GraphClustering.Cycle.Diag
end
