module

public import PathColorUniform
public import PathMatrixGraph
public import DegreeLaw

/-! The graph envelope T_j in Step 7. Every simple path has distinct
unordered edges, so its conditional first moment factors exactly. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset Degree

variable {n j ℓ : ℕ} {δ R τ A C : ℝ} {η : Param ℓ}

def index (v w : Fin n) : Edge n := if v < w then (v,w) else (w,v)

def envelope (A : ℝ) (g : Graph n) : Mat n := Matrix.of fun v w =>
  bit (g (index v w)) + A / n

def pathIndex (p : Fin (j+1) → Fin n) (i : Fin j) : Edge n :=
  index (p i.castSucc) (p i.succ)

theorem pathIndex_injective {p : Fin (j+1) → Fin n} (hp : Function.Injective p) :
    Function.Injective (pathIndex p) := by
  intro i k h
  unfold pathIndex index at h
  split_ifs at h <;> obtain ⟨h₁,h₂⟩ := Prod.mk.inj h <;>
    have he := congrArg Fin.val (hp h₁) <;> have he' := congrArg Fin.val (hp h₂) <;>
    simp only [Fin.val_castSucc, Fin.val_succ] at he he' <;> omega

private theorem distinct_edge_avg (q : Edge n → ℝ) (I : Fin j → Edge n)
    (hi : Function.Injective I) (a : ℝ) :
    edgeAvg q (fun g => ∏ i, (bit (g (I i)) + a)) = ∏ i, (q (I i) + a) := by
  let S := univ.image I
  have h (f : Edge n → ℝ) : (∏ e, if e ∈ S then f e else 1) = ∏ i, f (I i) := by
    rw [← prod_filter, show univ.filter (· ∈ S) = S by ext; simp]
    exact prod_image hi.injOn
  let w := fun e b => coin (q e) b * (if e ∈ S then bit b + a else 1)
  calc
    _ = ∑ g : Graph n, ∏ e, w e (g e) := by
      unfold edgeAvg
      apply sum_congr rfl
      intro g _
      unfold w
      rw [prod_mul_distrib, h (fun e => bit (g e) + a)]
    _ = ∏ e, ∑ b, w e b := (Fintype.prod_sum (κ := fun _ => Bool) w).symm
    _ = ∏ e, if e ∈ S then q e + a else 1 := by
      apply prod_congr rfl
      intro e _
      by_cases he : e ∈ S <;> simp [w, he, coin, bit]
      ring
    _ = _ := h (fun e => q e + a)

/-- The mean envelope along a single simple path. -/
theorem path_envelope_mean (q : Edge n → ℝ) (A : ℝ)
    {p : Fin (j+1) → Fin n} (hp : Function.Injective p) :
    edgeAvg q (fun g => product (envelope A g) p) =
      ∏ i, (q (pathIndex p i) + A/n) :=
  distinct_edge_avg q _ (pathIndex_injective hp) _

theorem total_conditional (hn : 0 < n) (hA : 0 ≤ A) (q : Edge n → ℝ)
    (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) (C/n)) (j : ℕ) :
    edgeAvg q (fun g => total (envelope A g) j) ≤ n * (C+A)^j := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hC : 0 ≤ C := by
    let i : Fin n := ⟨0,hn⟩
    have hh := (le_div_iff₀ hn').mp ((hq (i,i)).1.trans (hq (i,i)).2)
    simpa using hh
  let F (p : Fin (j+1) → Fin n) (g : Graph n) :=
    if Function.Injective p then product (envelope A g) p else 0
  have h (p : Fin (j+1) → Fin n) :
      edgeAvg q (F p) ≤ ((C+A)/n)^j := by
    by_cases hp : Function.Injective p
    · simp only [F, ite_eq_left hp]
      rw [path_envelope_mean q A hp]
      calc
        _ ≤ ∏ _i : Fin j, ((C+A)/n) := by
          refine prod_le_prod₀ (fun i _ => add_nonneg (hq _).1 (by positivity)) ?_
          intro i _
          rw [add_div]
          exact add_le_add (hq _).2 le_rfl
        _ = _ := by simp [div_pow]
    · simp only [F, ite_eq_right hp, edgeAvg, mul_zero, sum_const_zero]
      positivity
  calc
    _ = ∑ p, edgeAvg q (F p) := by
      unfold edgeAvg total F
      simp only [mul_sum]
      exact sum_comm
    _ ≤ ∑ _p : Fin (j+1) → Fin n, ((C+A)/n)^j := sum_le_sum fun p _ => h p
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, pow_succ, div_pow]
      field_simp

theorem total_mean (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hA : 0 ≤ A) (j : ℕ) :
    graphAvg (n := n) η τ (fun g => total (envelope A g) j) ≤ n * (2*R^2/δ + A)^j := by
  calc
    _ ≤ ∑ x : Fin n → Label ℓ, (∏ i, labelWeight η (x i)) * (n * (2*R^2/δ + A)^j) := by
      refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (total_conditional hn hA _ (rate_bounds hδ hη ht x) j) ?_
      exact prod_nonneg fun i _ => div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)
    _ = _ := by
      rw [← sum_mul, product_total (w := fun _ : Fin n => labelWeight η)
        (fun _ => label_total hη), one_mul]

theorem centered_envelope (hδ : 0 < δ) (hη : InBox δ R η)
    {g : Graph n} (hg : Upper g) (J : Fin n → Fin ℓ) (v w : Fin n) :
    |centered (fromGraph η g J) v w| ≤ envelope (R^2/δ) g v w := by
  have hm : δ ≤ mean η := by
    calc
      δ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hmean := hδ.trans_le hm
  have hv := hδ.trans_le (hη.rate (J v))
  have hw := hδ.trans_le (hη.rate (J w))
  have hR := hv.trans_le (hη.rate_le _)
  have ha : (fromGraph η g J).A v w = bit (g (index v w)) := by
    unfold index
    split
    next h =>
      have he : g (w,v) ≠ true := fun he => (hg w v he).not_gt h
      simp [fromGraph, bit, he]
    next h =>
      have he : g (v,w) ≠ true := fun he => h (hg v w he)
      simp [fromGraph, bit, he]
  have hb : 0 ≤ bit (g (index v w)) := by unfold bit; split <;> simp
  rw [centered, Matrix.of_apply, ha, envelope, Matrix.of_apply]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg hb]
  refine add_le_add le_rfl ?_
  simp only [fromGraph]
  rw [abs_of_nonneg (by positivity), mul_div_cancel₀ _ hmean.ne', ← mul_div_assoc]
  have hnum : η.2 (J v) * η.2 (J w) ≤ R^2 := by
    rw [sq]
    exact mul_le_mul (hη.rate_le _) (hη.rate_le _) hw.le hR.le
  exact div_le_div_of_nonneg_right (div_le_div₀ (sq_nonneg _) hnum hδ hm) (Nat.cast_nonneg _)

end GraphClustering.Path.Color
end
