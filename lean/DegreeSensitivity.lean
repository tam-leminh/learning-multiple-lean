module

public import DegreeGraph
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp

/-! Appendix N, Lean Lemma 17(i), Step 2. Sensitivity of degree frequencies
to changing an edge and of conditional means to changing a vertex label. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Degree
open Finset Function

variable {n ℓ : ℕ}

/-- Changing one edge affects at most its two endpoints. -/
theorem freq_edge_lip (hn : 0 < n) (k : ℕ) (i : Edge n) (g g' : Graph n)
    (h : ∀ j, j ≠ i → g j = g' j) : |freq k g - freq k g'| ≤ 2/(n:ℝ) := by
  have he (v : Fin n) (hv : i.1 ≠ v) (hv' : i.2 ≠ v) : degree g v = degree g' v := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp [hv, hv']
    rw [h j hj]
  unfold freq
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hn).le
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ v : Fin n, ((if i.1 = v then (1 : ℝ) else 0) + if i.2 = v then 1 else 0) := by
      apply sum_le_sum
      intro v _
      by_cases hv : i.1 = v
      · split_ifs <;> norm_num
      by_cases hv' : i.2 = v
      · split_ifs <;> norm_num
      simp [hv, hv', he v hv hv']
    _ = 2 := by rw [sum_add_distrib]; norm_num

private def weight (p : Edge n → ℝ) (g : Graph n) := ∏ e, coin (p e) (g e)

private theorem weight_total (p : Edge n → ℝ) : ∑ g, weight p g = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i => coin (p i))]
  simp [coin]

/-- Pair each graph with the one obtained by toggling i. The two terms of
the expectation difference then contain the same product over other edges. -/
private theorem avg_one (hn : 0 < n) (k : ℕ) (p q : Edge n → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (i : Edge n)
    (hpq : ∀ j, j ≠ i → p j = q j) :
    |edgeAvg p (freq k) - edgeAvg q (freq k)| ≤ |p i - q i| * (2/n) := by
  let T (g : Graph n) := update g i (!g i)
  have hinv : Involutive T := by intro g; simp [T]
  let D (g : Graph n) := weight p g * freq k g - weight q g * freq k g
  let B := |p i - q i| * (2/n)
  have hpt (g : Graph n) : |D g + D (T g)| ≤ (weight p g + weight p (T g)) * B := by
    let W := ∏ e ∈ univ.erase i, coin (p e) (g e)
    have hW : 0 ≤ W := by
      apply prod_nonneg
      intro e _
      unfold coin
      split
      · exact (hp e).1
      exact sub_nonneg.mpr (hp e).2
    have hw (r : Edge n → ℝ) (z : Graph n) (hr : ∀ e, e ≠ i → p e = r e)
        (hz : ∀ e, e ≠ i → g e = z e) :
        weight r z = coin (r i) (z i) * W := by
      unfold weight W
      rw [← mul_prod_erase univ (fun j => coin (r j) (z j)) (mem_univ i)]
      congr 1
      apply prod_congr rfl
      intro j hj
      have hji := (mem_erase.mp hj).1
      rw [hr j hji, hz j hji]
    have hT (j : Edge n) (hj : j ≠ i) : g j = T g j := by simp [T, hj]
    have hh : T g i = !g i := by simp [T]
    have he : weight p g + weight p (T g) = W := by
      rw [hw p g (by simp) (by simp), hw p (T g) (by simp) hT, hh]
      cases g i <;> simp [coin] <;> ring
    rw [he]
    have hd : D g + D (T g) = W * ((coin (p i) (g i) - coin (q i) (g i)) *
        (freq k g - freq k (T g))) := by
      unfold D
      rw [hw p g (by simp) (by simp), hw q g hpq (by simp), hw p (T g) (by simp) hT,
        hw q (T g) hpq hT, hh]
      cases g i <;> simp [coin] <;> ring
    have hc : |coin (p i) (g i) - coin (q i) (g i)| = |p i - q i| := by
      cases g i <;> simp [coin]
      exact abs_sub_comm _ _
    rw [hd, abs_mul, abs_of_nonneg hW, abs_mul, hc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (freq_edge_lip hn k i g (T g) hT) (abs_nonneg _)) hW
  have hsum (F : Graph n → ℝ) : ∑ g, F (T g) = ∑ g, F g :=
    Fintype.sum_equiv (hinv.toPerm T) _ _ (fun _ => rfl)
  have h := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun g _ => hpt g)
  rw [sum_add_distrib, hsum D, ← sum_mul, sum_add_distrib, hsum (weight p),
    weight_total, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have hh : ∑ g, D g = edgeAvg p (freq k) - edgeAvg q (freq k) := by
    unfold D
    rw [sum_sub_distrib]
    rfl
  rw [hh] at h
  change _ ≤ B
  linarith only [h]

/-- Replace the edge probabilities one coordinate at a time. -/
private theorem avg_replace (hn : 0 < n) (k : ℕ) (p q : Edge n → ℝ)
    (hp : ∀ e, p e ∈ Set.Icc (0:ℝ) 1) (hq : ∀ e, q e ∈ Set.Icc (0:ℝ) 1)
    (S : Finset (Edge n)) (hpq : ∀ j, j ∉ S → p j = q j) :
    |edgeAvg p (freq k) - edgeAvg q (freq k)| ≤ (∑ j ∈ S, |p j - q j|) * (2/n) := by
  induction S using Finset.induction_on generalizing p with
  | empty =>
    have he : p = q := funext fun j => hpq j (by simp)
    simp [he]
  | @insert i S hi ih =>
    let r := update p i (q i)
    have hri : r i = q i := by simp [r]
    have hrj (j : Edge n) (hj : j ≠ i) : p j = r j := by simp [r, hj]
    have hr : ∀ e, r e ∈ Set.Icc (0:ℝ) 1 := by
      intro e
      by_cases he : e = i
      · subst e; rw [hri]; exact hq i
      rw [← hrj e he]; exact hp e
    have hrq (j : Edge n) (hj : j ∉ S) : r j = q j := by
      by_cases he : j = i
      · subst j; exact hri
      rw [← hrj j he]; exact hpq j (by simp [he, hj])
    have hsum : ∑ j ∈ S, |r j - q j| = ∑ j ∈ S, |p j - q j| := by
      apply sum_congr rfl
      intro j hj
      rw [← hrj j (by rintro rfl; exact hi hj)]
    refine (abs_sub_le _ (edgeAvg r (freq k)) _).trans ?_
    refine (add_le_add (avg_one hn k p r hp i hrj) (ih r hr hrq)).trans_eq ?_
    rw [hri, sum_insert hi, add_mul, hsum]

/-- Only incident probabilities can change. Bounding the row and column of
ordered pairs separately costs at most 2n times the probability cap. -/
private theorem rate_sum_diff {C : ℝ} {η : Param ℓ} {τ : ℝ}
    (hn : 0 < n) (hC : 0 ≤ C)
    (hp : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ∈ Set.Icc (0:ℝ) (C/n))
    (i : Fin n) (x y : Fin n → Label ℓ) (h : ∀ j, j ≠ i → x j = y j) :
    (∑ j, |edgeRate η τ x j - edgeRate η τ y j|) ≤ 2 * C := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  calc
    _ ≤ ∑ j : Edge n, ((if j.1 = i then C/n else 0) + if j.2 = i then C/n else 0) := by
      apply sum_le_sum
      intro j _
      have he : |edgeRate η τ x j - edgeRate η τ y j| ≤ C/n := by
        rw [abs_sub_le_iff]
        exact ⟨(sub_le_self _ (hp y j).1).trans (hp x j).2,
          (sub_le_self _ (hp x j).1).trans (hp y j).2⟩
      by_cases h1 : j.1 = i
      · rw [ite_eq_left h1]; exact he.trans (le_add_of_nonneg_right (by split <;> positivity))
      by_cases h2 : j.2 = i
      · rw [ite_eq_left h2, ite_eq_right h1, zero_add]; exact he
      simp [h1, h2, edgeRate, h _ h1, h _ h2]
    _ = 2 * C := by
      rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type]
      rw [sum_comm]
      simp
      field_simp
      ring

/-- Sensitivity of the conditional mean degree frequency to replacing one label. -/
theorem edgeAvg_lip {C : ℝ} {η : Param ℓ} {τ : ℝ} (hn : 0 < n) (hC : 0 ≤ C)
    (hp : ∀ x : Fin n → Label ℓ, ∀ e, edgeRate η τ x e ∈ Set.Icc (0:ℝ) (C/n))
    (hcn : C ≤ n) (k : ℕ) (i : Fin n) (x y : Fin n → Label ℓ)
    (h : ∀ j, j ≠ i → x j = y j) :
    |edgeAvg (edgeRate η τ x) (freq k) - edgeAvg (edgeRate η τ y) (freq k)| ≤ 4*C/n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hp' (z : Fin n → Label ℓ) (e : Edge n) : edgeRate η τ z e ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(hp z e).1, (hp z e).2.trans ((div_le_one hn').mpr hcn)⟩
  refine (avg_replace hn k _ _ (hp' x) (hp' y) univ (by simp)).trans ?_
  exact (mul_le_mul_of_nonneg_right (rate_sum_diff hn hC hp i x y h)
    (by positivity : (0:ℝ) ≤ 2/n)).trans_eq (by ring)

end GraphClustering.Degree
end
