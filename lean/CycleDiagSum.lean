module

public import CycleDiagBounds

/-! Summation of the weighted counts over residual diagrams, allowing an
extra square root of L for each end of a mean block. -/

@[expose] public section
open Finset Real MeasureTheory
open scoped Classical
namespace GraphClustering.Cycle.Diag
noncomputable section

variable {n M p r b h : ℕ} {C K J L : ℝ}

private theorem scale (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : cycleError M n L ≤ 1) (hr : r ≤ 2*p) :
    (M:ℝ)^(p+r) * (L^(3*r) * (n:ℝ)^(-((p:ℝ)+r)/3)) ≤
      cycleError M n L ^ p := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have he : (n:ℝ)^(-((p:ℝ)+r)/3) = ((n:ℝ)^(-(1:ℝ)/3))^(p+r) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    push_cast
    ring_nf
  rw [he]
  have hl : L^(3*r) ≤ (L^2)^(p+r) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hL (by omega)
  calc
    _ ≤ (M:ℝ)^(p+r) * ((L^2)^(p+r) * ((n:ℝ)^(-(1:ℝ)/3))^(p+r)) := by gcongr
    _ = cycleError M n L ^ (p+r) := by unfold cycleError; simp only [mul_pow]; ring
    _ ≤ _ := pow_le_pow_of_le_one (by unfold cycleError; positivity) ha (Nat.le_add_right _ _)

def base (C K J : ℝ) := countConstant (C^4*K*J)

theorem base_nonneg (hK : 0 ≤ K) (hJ : 0 ≤ J) : 0 ≤ base C K J := by
  unfold base countConstant
  positivity

private theorem class_bound
    (hn : 1 ≤ n) (hL : 1 ≤ L) (ha : cycleError M n L ≤ 1)
    (hC : 1 ≤ C) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hh : 1 ≤ h) (hb : b ≤ h) (hp : 1 ≤ p)
    (ht : b ≤ 2*p) (hr : r ≤ 2*p) :
    (h:ℝ)^b * C^b * (K^p * (p:ℝ)^p * ((2*b*M).choose (p+r) : ℝ) *
        (C^b * (J^p * (L^(3*r) * (n:ℝ)^(-((p:ℝ)+r)/3))))) ≤
        (base C K J * (h:ℝ)^5 * cycleError M n L)^p := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let S := L^(3*r) * (n:ℝ)^(-((p:ℝ)+r)/3)
  have hS : 0 ≤ S := by unfold S; positivity
  have hpow : C^b * C^b ≤ (C^4)^p := by
    rw [← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hC (by omega)
  calc
    _ = C^b * C^b * (K*J)^p * (h:ℝ)^b * ((p:ℝ)^p * ((2*b*M).choose (p+r) : ℝ)) * S := by
      unfold S
      rw [mul_pow K]
      ring
    _ ≤ (C^4)^p * (K*J)^p * (h:ℝ)^b *
        (((2 * exp 1)^3)^p * (b:ℝ)^(p+r) * (M:ℝ)^(p+r)) * S := by
      have hc := length_cancellation hp hr b M
      gcongr
    _ = (base C K J)^p * ((h:ℝ)^b * (b:ℝ)^(p+r)) * ((M:ℝ)^(p+r) * S) := by
      unfold base countConstant
      simp only [mul_pow]
      ring
    _ ≤ (base C K J)^p * ((h:ℝ)^5)^p * (cycleError M n L)^p := by
      have hx := base_nonneg (C := C) hK hJ
      exact mul_le_mul (mul_le_mul_of_nonneg_left (trace_power hh hb ht hr)
        (by positivity)) (scale hn hL ha hr) (by positivity) (by positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]

/-- Finite diagrams split by two integer statistics. -/
theorem sum_classes {α : Type*} [Fintype α] (p r : α → ℕ) (w : α → ℝ)
    {d : ℕ} {x : ℝ} (hx : 0 ≤ x) (hs : 27 * x ≤ 1/2)
    (hw : ∀ a, w a ≠ 0 → d ≤ p a ∧ r a ≤ 2 * p a)
    (hc : ∀ i j : ℕ, d ≤ i → j ≤ 2*i →
      (∑ a, if p a = i ∧ r a = j then w a else 0) ≤ x^i) :
    (∑ a, w a) ≤ 2 * (27*x)^d := by
  let T := univ.image fun a => p a - d
  obtain ⟨ht,hb⟩ := diagram_series hx hs d
  refine le_trans ?_ ((ht.sum_le_tsum T (fun i _ => by unfold diagramTerm; positivity)).trans hb)
  calc
    _ = ∑ l ∈ T, ∑ j ∈ range (2*(l+d)+1),
        ∑ a, if p a = l+d ∧ r a = j then w a else 0 := by
      rw [show (∑ l ∈ T, ∑ j ∈ range (2*(l+d)+1),
        ∑ a, if p a = l+d ∧ r a = j then w a else 0) =
          ∑ a, ∑ l ∈ T, ∑ j ∈ range (2*(l+d)+1),
            if p a = l+d ∧ r a = j then w a else 0 from by
              rw [sum_comm (s := univ)]
              exact sum_congr rfl fun _ _ => sum_comm]
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : w a = 0
      · simp [ha]
      obtain ⟨hd,hr⟩ := hw a ha
      rw [sum_eq_single_of_mem (p a - d) (show p a - d ∈ T from mem_image_of_mem (fun z => p z - d) (mem_univ a))]
      · rw [Nat.sub_add_cancel hd, sum_eq_single_of_mem (r a)
          (mem_range.mpr (Nat.lt_succ_of_le hr))]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
      · intro l _ hl
        have hn : p a ≠ l+d := by omega
        simp [hn]
    _ ≤ ∑ l ∈ T, diagramTerm x (l+d) := by
      refine sum_le_sum fun l _ => ?_
      refine (sum_le_sum fun j hj => hc (l+d) j (by omega)
        (Nat.le_of_lt_succ (mem_range.mp hj))).trans ?_
      rw [sum_const, card_range, nsmul_eq_mul, diagramTerm]
      push_cast
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by
        linarith [Nat.cast_nonneg (α := ℝ) (l+d)] : (1:ℝ) ≤
        2*((l:ℝ)+d)+1) (by decide : (3:ℕ) ≠ 0)) (by positivity)

variable {τ ι κ σ : Type} [Fintype τ] [DecidableEq τ]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def mass (M : ℕ) (mix : Bool) (A : τ → Coordinate ι κ) : ℝ :=
  ∑ k : τ → Order M, ∑ f : Pts k → Pts k,
    if Valid k mix f ∧ Residual k f then |term A k f| else 0

theorem total_le_mass (M : ℕ) (mix : Bool) (A : τ → Coordinate ι κ) (s : τ → σ) :
    |total M mix A s Residual| ≤ mass M mix A := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun f _ => ?_)
  split_ifs with h h' h'
  · exact le_rfl
  · exact (h' ⟨h.1,h.2.2⟩).elim
  · rw [abs_zero]; exact abs_nonneg _
  · rw [abs_zero]

private theorem term_bound (_hC : 1 ≤ C) (A : τ → Coordinate ι κ)
    (hA : ∀ i, Bounds M C L (A i)) (k : τ → Order M) (f : Pts k → Pts k) :
    |term A k f| ≤ (∏ i, 1 / (2 * ((k i).val : ℝ))) *
      (C^Fintype.card τ * |raw A k f|) := by
  rw [term, abs_mul, ← mul_assoc, ← card_univ, ← prod_const, ← prod_mul_distrib,
    Finset.abs_prod]
  refine mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_)
    (abs_nonneg _)
  intro i _
  rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * ((k i).val : ℝ)),
    one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right ((hA i).coef _ (k i).property) (by positivity)

/-- A single fixed set of residual traces. The two powers outside the
sum pay for choosing that set and summing the absolute label weights. -/
theorem mass_estimate (hC : 1 ≤ C) (hL : 1 ≤ L) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hn : 1 ≤ Fintype.card ι) (ha : cycleError M (Fintype.card ι) L ≤ 1)
    (A : τ → Coordinate ι κ) (hA : ∀ i, Bounds M C L (A i)) (mix : Bool)
    (hb : 1 ≤ Fintype.card τ) (hbh : Fintype.card τ ≤ h)
    (hs : 27 * (base C K J * (h:ℝ)^5 * cycleError M (Fintype.card ι) L) ≤ 1/2)
    (hi : ∀ k : τ → Order M, ∀ f : Pts k → Pts k, Valid k mix f → Residual k f →
      Fintype.card τ ≤ 2*P k f ∧ R k f ≤ 2*P k f)
    (hc : ∀ p r, (∑ k : τ → Order M, ∑ f : Pts k → Pts k,
      if Valid k mix f ∧ Residual k f ∧ P k f = p ∧ R k f = r then
        ∏ i, (1 / (2 * ((k i).val : ℝ))) else 0) ≤
      K^p * (p:ℝ)^p * ((2*Fintype.card τ*M).choose (p+r):ℝ))
    (hd : ∀ k : τ → Order M, ∀ f : Pts k → Pts k, Valid k mix f → Residual k f →
      |raw A k f| ≤ J^(P k f) * (L^(3*R k f) *
        (Fintype.card ι : ℝ)^(-((P k f:ℝ)+R k f)/3))) :
    (h:ℝ)^Fintype.card τ * C^Fintype.card τ * mass M mix A ≤
      2 * (27 * (base C K J * (h:ℝ)^5 * cycleError M (Fintype.card ι) L))^
        ((Fintype.card τ + 1)/2) := by
  have hx := base_nonneg (C := C) hK hJ
  have hv : 0 ≤ cycleError M (Fintype.card ι) L := by unfold cycleError; positivity
  unfold mass
  rw [← Fintype.sum_sigma (f := fun a : Σ k : τ → Order M, Pts k → Pts k =>
    if Valid a.1 mix a.2 ∧ Residual a.1 a.2 then |term A a.1 a.2| else 0), mul_sum]
  apply sum_classes (fun a => P a.1 a.2) (fun a => R a.1 a.2) _ (by positivity) hs
  · rintro ⟨k,f⟩ hw
    by_cases hh : Valid k mix f ∧ Residual k f
    · obtain ⟨ht,hr⟩ := hi k f hh.1 hh.2
      exact ⟨by dsimp; omega, hr⟩
    · simp [hh] at hw
  intro p r hp hr
  refine le_trans ?_ (class_bound hn hL ha hC hK hJ (hb.trans hbh) hbh
    (by omega : 1 ≤ p) (by omega) hr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hc p r) (by positivity)) (by positivity))
  rw [Fintype.sum_sigma]
  simp only [sum_mul, mul_sum]
  refine sum_le_sum fun k _ => sum_le_sum fun f _ => ?_
  by_cases hf : Valid k mix f ∧ Residual k f ∧ P k f = p ∧ R k f = r
  · obtain ⟨hv',hr',rfl,rfl⟩ := hf
    simp only [hv',hr',and_self,ite_true]
    have ht := term_bound hC A hA k f
    have hu := hd k f hv' hr'
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact ht.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity))
  · rw [ite_eq_right hf]
    by_cases he : P k f = p ∧ R k f = r
    · have hh : ¬ (Valid k mix f ∧ Residual k f) := fun h => hf ⟨h.1,h.2,he⟩
      simp [hh]
    · simp [he]

end
end GraphClustering.Cycle.Diag
