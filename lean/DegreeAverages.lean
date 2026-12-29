module

public import DegreeAveragesLaw
public import DegreeTail

/-! Appendix N, equation (34), for arbitrary bounded degree functions.
The labels enter both the Bernoulli parameters and, for a signed average,
the function being averaged. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Degree

open Finset Function Real

variable {n ℓ : ℕ} {η : Param ℓ} {δ R τ C t : ℝ}
variable {F : ℕ → ℝ}

/-- Separate a single Bernoulli coordinate from the remaining graph. -/
private theorem split_edge (p : Edge n → ℝ) (H : Graph n → ℝ) (i : Edge n) :
    edgeAvg p H =
      ∑ g : {j // j ≠ i} → Bool, (∏ j, coin (p j.val) (g j)) *
        (p i * H ((Equiv.funSplitAt i Bool).symm (true, g)) +
          (1 - p i) * H ((Equiv.funSplitAt i Bool).symm (false, g))) := by
  let T := Equiv.funSplitAt i Bool
  calc
    _ = ∑ z : Bool × ({j // j ≠ i} → Bool), (∏ j, coin (p j.val) (z.2 j)) *
        (coin (p i) z.1 * H (T.symm z)) := by
      apply Fintype.sum_equiv T
      intro g
      rw [T.symm_apply_apply, Fintype.prod_eq_mul_prod_subtype_ne _ i]
      change (coin (p i) (g i) * _) * H g = _ * (coin (p i) (g i) * H g)
      rw [mul_comm (coin (p i) (g i)), mul_assoc]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type, sum_comm]
      apply sum_congr rfl
      intro g _
      rw [Fintype.sum_bool, mul_add]
      rfl

private theorem edge_one {H : Graph n → ℝ} {d : ℝ} (i : Edge n)
    (hH : ∀ g g', (∀ j, j ≠ i → g j = g' j) → |H g - H g'| ≤ d)
    {p q : Edge n → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (hpq : ∀ j, j ≠ i → p j = q j) :
    |edgeAvg p H - edgeAvg q H| ≤ |p i - q i| * d := by
  let w (j : {j // j ≠ i}) := coin (p j.val)
  let T := (Equiv.funSplitAt i Bool).symm
  have hw (g : {j // j ≠ i} → Bool) : 0 ≤ ∏ j, w j (g j) := by
    apply prod_nonneg
    intro j _
    unfold w coin
    split
    · exact (hp _).1
    exact sub_nonneg.mpr (hp _).2
  rw [split_edge p H i, split_edge q H i, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ g : {j // j ≠ i} → Bool, (∏ j, w j (g j)) * (|p i - q i| * d) := by
      apply sum_le_sum
      intro g _
      have hh : |H (T (true, g)) - H (T (false, g))| ≤ d := by
        apply hH
        intro j hj
        simp [T, Equiv.funSplitAt, Equiv.piSplitAt, hj]
      have hq : ∏ j, coin (q j.val) (g j) = ∏ j, w j (g j) :=
        prod_congr rfl fun j _ => by rw [← hpq _ j.property]
      rw [hq]
      change |(∏ j, w j (g j)) * (p i * H (T (true, g)) + (1 - p i) * H (T (false, g))) -
        (∏ j, w j (g j)) * (q i * H (T (true, g)) + (1 - q i) * H (T (false, g)))| ≤ _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw g)]
      apply mul_le_mul_of_nonneg_left _ (hw g)
      have eq (a b : ℝ) : p i * a + (1 - p i) * b - (q i * a + (1 - q i) * b) =
          (p i - q i) * (a - b) := by ring
      rw [eq, abs_mul]
      exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    _ = _ := by rw [← sum_mul, product_total (w := w) (fun j => coin_total _), one_mul]

private theorem edge_variation {H : Graph n → ℝ} {d : ℝ}
    (hH : ∀ i g g', (∀ j, j ≠ i → g j = g' j) → |H g - H g'| ≤ d)
    {p q : Edge n → ℝ} (hp : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1)
    (hq : ∀ j, q j ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset (Edge n)) (he : ∀ j, j ∉ s → p j = q j) :
    |edgeAvg p H - edgeAvg q H| ≤ (∑ j ∈ s, |p j - q j|) * d := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    have h : p = q := funext fun j => he _ (notMem_empty _)
    simp [h]
  | @insert i s hi ih =>
    let r := update p i (q i)
    have hr (j) (hj : j ≠ i) : p j = r j := (update_of_ne hj _ _).symm
    have hr' (j) : r j ∈ Set.Icc (0 : ℝ) 1 := by
      by_cases hj : j = i
      · subst j; simpa [r] using hq i
      rw [← hr j hj]
      exact hp j
    have ht (j) (hj : j ∉ s) : r j = q j := by
      by_cases hij : j = i
      · subst j; simp [r]
      exact (hr j hij).symm.trans (he j (by simp [hij, hj]))
    have hs : (∑ j ∈ s, |r j - q j|) = ∑ j ∈ s, |p j - q j| :=
      sum_congr rfl fun j hj => by rw [hr j (by rintro rfl; exact hi hj)]
    refine (abs_sub_le _ (edgeAvg r H) _).trans ?_
    refine (add_le_add (edge_one i (hH i) hp hr) (ih hr' ht)).trans_eq ?_
    rw [hs, sum_insert hi, add_mul]
    simp [r]

private theorem edge_lip (hn : 0 < n) (hF : ∀ k, |F k| ≤ 1)
    (s : Bool) (x : Fin n → Label ℓ) (i : Edge n) (g g' : Graph n)
    (h : ∀ j, j ≠ i → g j = g' j) :
    |degreeAverage s F x g - degreeAverage s F x g'| ≤ 4 / (n : ℝ) := by
  have hdeg (v) (h₁ : i.1 ≠ v) (h₂ : i.2 ≠ v) : degree g v = degree g' v := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj, h₁, h₂]
    rw [h j hj]
  unfold degreeAverage
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hn).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v : Fin n, ((if i.1 = v then (2:ℝ) else 0) + if i.2 = v then 2 else 0) := by
      apply sum_le_sum
      intro v _
      rw [← mul_sub, abs_mul]
      have hs : |(if s then (if (x v).2 then 1 else -1) else 1 : ℝ)| = 1 := by
        split_ifs <;> norm_num
      rw [hs, one_mul]
      have hh : |F (degree g v) - F (degree g' v)| ≤ 2 :=
        (abs_sub _ _).trans ((add_le_add (hF _) (hF _)).trans_eq (by norm_num))
      by_cases hv : i.1 = v
      · split_ifs <;> linarith
      by_cases hv' : i.2 = v
      · simpa [hv, hv'] using hh
      simp [hv, hv', hdeg v hv hv']
    _ = _ := by rw [sum_add_distrib]; norm_num

private theorem label_lip (hn : 0 < n) (hF : ∀ k, |F k| ≤ 1)
    (s : Bool) (x y : Fin n → Label ℓ) (i : Fin n) (h : ∀ j, j ≠ i → x j = y j)
    (g : Graph n) :
    |degreeAverage s F x g - degreeAverage s F y g| ≤ 2 / (n : ℝ) := by
  unfold degreeAverage
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),
    ← sum_sub_distrib, sum_eq_single i]
  · refine div_le_div_of_nonneg_right ?_ (Nat.cast_pos.mpr hn).le
    rw [← sub_mul, abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hF _)).trans
    split_ifs <;> norm_num
  · intro j _ hj
    simp [h j hj]
  · simp

private theorem incident_rates (hn : 0 < n) (hC : 0 ≤ C)
    (hp : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ∈ Set.Icc (0:ℝ) (C/n))
    (i : Fin n) (x y : Fin n → Label ℓ) (h : ∀ j, j ≠ i → x j = y j) :
    (∑ j, |edgeRate η τ x j - edgeRate η τ y j|) ≤ 2 * C := by
  calc
    _ ≤ ∑ j : Edge n, ((if j.1 = i then C/n else 0) + if j.2 = i then C/n else 0) := by
      apply sum_le_sum
      intro j _
      have hj : |edgeRate η τ x j - edgeRate η τ y j| ≤ C/n :=
        abs_sub_le_iff.mpr ⟨(sub_le_self _ (hp y j).1).trans (hp x j).2,
          (sub_le_self _ (hp x j).1).trans (hp y j).2⟩
      by_cases h₁ : j.1 = i
      · rw [ite_eq_left h₁]
        exact hj.trans (le_add_of_nonneg_right (by split <;> positivity))
      by_cases h₂ : j.2 = i
      · simpa [h₁, h₂] using hj
      simp [h₁, h₂, edgeRate, h _ h₁, h _ h₂]
    _ = _ := by
      rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
      simp
      field_simp
      ring

/-- Changing one vertex affects the sign of its own term and the rates
of its incident edges. -/
private theorem conditional_lip (hn : 0 < n) (hF : ∀ k, |F k| ≤ 1) (s : Bool)
    (hC : 0 ≤ C) (hcn : C ≤ n)
    (hp : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ∈ Set.Icc (0:ℝ) (C/n))
    (i : Fin n) (x y : Fin n → Label ℓ) (h : ∀ j, j ≠ i → x j = y j) :
    |edgeAvg (edgeRate η τ x) (degreeAverage s F x) -
      edgeAvg (edgeRate η τ y) (degreeAverage s F y)| ≤ 8 * (1 + C) / n := by
  have hq (z : Fin n → Label ℓ) (j : Edge n) : edgeRate η τ z j ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hp z j).1, (hp z j).2.trans (div_le_one_of_le₀ hcn (Nat.cast_nonneg _))⟩
  have hu := (edge_variation (edge_lip hn hF s x) (hq x) (hq y) univ (by simp)).trans
    (mul_le_mul_of_nonneg_right (incident_rates hn hC hp i x y h)
      (show 0 ≤ 4 / (n : ℝ) by positivity))
  have hv : |edgeAvg (edgeRate η τ y) (degreeAverage s F x) -
      edgeAvg (edgeRate η τ y) (degreeAverage s F y)| ≤ 2 / (n : ℝ) := by
    let w (j : Edge n) := coin (edgeRate η τ y j)
    unfold edgeAvg
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ g : Graph n, (∏ j, w j (g j)) * (2 / (n : ℝ)) := by
        apply sum_le_sum
        intro g _
        have hpos : 0 ≤ ∏ j, coin (edgeRate η τ y j) (g j) := by
          apply prod_nonneg
          intro j _
          unfold coin
          split
          · exact (hq y j).1
          exact sub_nonneg.mpr (hq y j).2
        rw [← mul_sub, abs_mul, abs_of_nonneg hpos]
        exact mul_le_mul_of_nonneg_left (label_lip hn hF s x y i h g) hpos
      _ = _ := by rw [← sum_mul, product_total (w := w) (fun _ => coin_total _), one_mul]
  refine (abs_sub_le _ (edgeAvg (edgeRate η τ y) (degreeAverage s F x)) _).trans ?_
  apply (add_le_add hu hv).trans
  rw [← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

private theorem two_tails {L X : Type*} [Fintype L] [Fintype X]
    (p : L → ℝ) (q : L → X → ℝ) (H : L → X → ℝ) (m : L → ℝ) (M t B : ℝ)
    (h₁ : ∀ x, 0 ≤ p x) (h₂ : ∀ x g, 0 ≤ q x g)
    (h₃ : ∑ x, p x = 1) (h₄ : ∀ x, ∑ g, q x g = 1)
    (hp : ∑ x, p x * (if t/2 < |m x - M| then 1 else 0) ≤ 2 * B)
    (hq : ∀ x, ∑ g, q x g * (if t/2 < |H x g - m x| then 1 else 0) ≤ 2 * B) :
    ∑ x, p x * (∑ g, q x g * (if t < |H x g - M| then 1 else 0)) ≤ 4 * B := by
  have h (x : L) (g : X) :
      (if t < |H x g - M| then (1:ℝ) else 0) ≤
      (if t/2 < |H x g - m x| then 1 else 0) + (if t/2 < |m x - M| then 1 else 0) := by
    have htri := abs_sub_le (H x g) (m x) M
    split_ifs <;> linarith
  have hc (x : L) :
      (∑ g, q x g * (if t < |H x g - M| then 1 else 0)) ≤
      2 * B + (if t/2 < |m x - M| then 1 else 0) := by
    apply le_trans (sum_le_sum (s := univ) fun g _ => mul_le_mul_of_nonneg_left (h x g) (h₂ x g))
    simp only [mul_add, sum_add_distrib, ← sum_mul, h₄, one_mul]
    exact add_le_add (hq x) le_rfl
  apply le_trans (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (hc x) (h₁ x))
  simp only [mul_add, sum_add_distrib, ← sum_mul, h₃, one_mul]
  linarith only [hp]

private theorem edge_variance_bound (hC : 0 ≤ C) (hn : 0 < n) :
    (4 / (n : ℝ)) ^ 2 * (∑ _ : Edge n, C / n) ≤ 64 * (1 + C) ^ 2 / n := by
  calc
    _ = (16 * C) / n := by
      simp only [sum_const, card_univ, Edge, Fintype.card_prod, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)

private theorem label_variance_bound (C : ℝ) (hn : 0 < n) :
    (8 * (1 + C) / n) ^ 2 * (∑ _ : Fin n, (1 : ℝ)) ≤ 64 * (1 + C) ^ 2 / n := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  apply le_of_eq
  field_simp
  ring

/-- Equation (34) for a bounded function of the degree, with or without
a sign. The probability is under the full law of labels and graph. -/
theorem degreeAverage_tail [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 1 + 2 * R ^ 2 / δ ≤ n) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (s : Bool) {F : ℕ → ℝ} (hF : ∀ k, |F k| ≤ 1) :
    jointAvg (n := n) η τ (fun x g =>
      if t < |degreeAverage s F x g - jointAvg (n := n) η τ (degreeAverage s F)| then 1 else 0) ≤
    4 * Real.exp (-(n * t ^ 2) / (1024 * (1 + 2 * R ^ 2 / δ) ^ 2)) := by
  let C := 2 * R ^ 2 / δ
  have hC : 0 ≤ C := by unfold C; positivity
  change 1 + C ≤ (n : ℝ) at hn
  have hcn : C ≤ (n : ℝ) := by linarith
  have hn' : 0 < n := Nat.cast_pos.mp (show (0 : ℝ) < n by linarith)
  have hl (u : Label ℓ) : 0 ≤ labelWeight η u :=
    div_nonneg (hδ.le.trans (hη.weight u.1)) (by norm_num)
  have hp (x : Fin n → Label ℓ) (e : Edge n) :
      edgeRate η τ x e ∈ Set.Icc (0 : ℝ) (C / n) := rate_bounds hδ hη ht x e
  have he (x : Fin n → Label ℓ) (e : Edge n) (b : Bool) :
      0 ≤ coin (edgeRate η τ x e) b := by
    unfold coin
    split
    · exact (hp x e).1
    exact sub_nonneg.mpr ((hp x e).2.trans (div_le_one_of_le₀ hcn (by positivity)))
  have ht1' : t / 2 ≤ 1 := by linarith
  rw [show -(n * t ^ 2) / (1024 * (1 + 2 * R ^ 2 / δ) ^ 2) =
    -(n * (t / 2) ^ 2) / (4 * (64 * (1 + C) ^ 2)) by
      change -(n * t ^ 2) / (1024 * (1 + C) ^ 2) = _
      field_simp
      ring]
  refine two_tails (fun x : Fin n → Label ℓ => ∏ i, labelWeight η (x i))
    (fun x (g : Graph n) => ∏ e, coin (edgeRate η τ x e) (g e))
    (degreeAverage s F) (fun x => edgeAvg (edgeRate η τ x) (degreeAverage s F x))
    (jointAvg (n := n) η τ (degreeAverage s F)) t _
    (fun _ => prod_nonneg fun _ _ => hl _) (fun _ _ => prod_nonneg fun _ _ => he _ _ _)
    (product_total (w := fun _ : Fin n => labelWeight η) (fun _ => label_total hη))
    (fun x => product_total (w := fun e => coin (edgeRate η τ x e)) (fun _ => coin_total _)) ?_ ?_
  · have hd : 8 * (1 + C) / n ≤ 2 * (64 * (1 + C) ^ 2) / n :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)
    exact finite_tail_opt (w := fun _ : Fin n => labelWeight η) (p := fun _ => 1)
      (H := fun x => edgeAvg (edgeRate η τ x) (degreeAverage s F x))
      (fun _ => hl) (fun _ => label_total hη) (fun _ => (0, false))
      (fun _ => sub_le_self _ (hl _)) (by positivity)
      (conditional_lip hn' hF s hC hcn hp) hn' (by positivity) (label_variance_bound C hn') hd
      (by positivity) ht1'
  · intro x
    have hd : 4 / (n : ℝ) ≤ 2 * (64 * (1 + C) ^ 2) / n :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg C]) (by positivity)
    have ha (i : Edge n) : 1 - coin (edgeRate η τ x i) false ≤ C / n := by
      simpa [coin] using (hp x i).2
    exact finite_tail_opt (w := fun e => coin (edgeRate η τ x e)) (p := fun _ => C / n)
      (H := degreeAverage s F x) (he x) (fun _ => coin_total _) (fun _ => false) ha (by positivity)
      (edge_lip hn' hF s x) hn' (by positivity) (edge_variance_bound hC hn') hd
      (by positivity) ht1'

end GraphClustering.Degree
end
