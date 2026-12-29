module

public import Degree
public import Mathlib.Tactic.FieldSimp

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

private theorem ratio_bound {x y t u : ℝ} (ht : 0 < t) (hu : 0 < u)
    (hy : 0 ≤ y) (hyu : y ≤ u) :
    t * |x/t - y/u| ≤ |x-y| + |t-u| := by
  have h : t * (x/t - y/u) = x-y + (u-t) * (y/u) := by field_simp; ring
  calc
    _ = |t * (x/t - y/u)| := by rw [abs_mul, abs_of_pos ht]
    _ ≤ |x-y| + |(u-t)*(y/u)| := by rw [h]; exact abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hy hu.le), abs_sub_comm u]
      exact add_le_add le_rfl
        (mul_le_of_le_one_right (abs_nonneg _) ((div_le_one hu).mpr hyu))

/-- The gap pays for one more term of the geometric recurrence at every order. -/
private theorem ratio_pow_bound {x y t u g : ℝ}
    (ht : 0 < t) (hu : 0 < u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hg : 0 < g) (hxt : x + g ≤ t) (hyu : y ≤ u) (k : ℕ) :
    |(x/t)^k - (y/u)^k| ≤ (|x-y| + |t-u|)/g := by
  let E := |x-y| + |t-u|
  have hE : 0 ≤ E := by unfold E; positivity
  have hxt0 := div_nonneg hx ht.le
  have hyu0 := div_nonneg hy hu.le
  have hyu1 := (div_le_one hu).mpr hyu
  change _ ≤ E/g
  induction k with
  | zero => simpa using div_nonneg hE hg.le
  | succ k ih =>
    have h : (x/t)^(k+1) - (y/u)^(k+1) =
        (x/t)*((x/t)^k - (y/u)^k) + (x/t-y/u)*(y/u)^k := by ring
    calc
      _ ≤ |(x/t)*((x/t)^k - (y/u)^k)| + |(x/t-y/u)*(y/u)^k| := by
        rw [h]; exact abs_add_le _ _
      _ ≤ (x/t)*(E/g) + |x/t-y/u| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hxt0, abs_of_nonneg (pow_nonneg hyu0 _)]
        exact add_le_add (mul_le_mul_of_nonneg_left ih hxt0)
          (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hyu0 hyu1))
      _ ≤ (x/t)*(E/g) + E/t := by
        apply add_le_add le_rfl
        rw [le_div_iff₀ ht, mul_comm]
        exact ratio_bound ht hu hy hyu
      _ = ((x+g)/t) * (E/g) := by field_simp
      _ ≤ E/g := mul_le_of_le_one_left (div_nonneg hE hg.le) ((div_le_one ht).mpr hxt)

private theorem exp_neg_side {x y : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) - Real.exp (-y) ≤ |x-y| := by
  have h : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (Real.exp_pos (-x)).le
  rw [← Real.exp_add, show -x+(x-y) = -y by ring] at he
  linarith only [he, mul_le_mul_of_nonneg_left (neg_le_abs (x-y)) (Real.exp_pos (-x)).le,
    mul_le_of_le_one_left (abs_nonneg (x-y)) h]

private theorem exp_neg_diff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  exact abs_sub_le_iff.mpr ⟨exp_neg_side hx, by rw [abs_sub_comm x]; exact exp_neg_side hy⟩

private theorem mul_unit_diff {x y t u : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) : |x*t-y*u| ≤ |x-y| + |t-u| := by
  rw [show x*t-y*u = (x-y)*u + x*(t-u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hx]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hu1)
    (mul_le_of_le_one_left (abs_nonneg _) hx1)

variable {ℓ : ℕ} {δ R : ℝ} {η η' : Param ℓ}

/-- Remove the common factor yⱼ^k / k! from the mixture components. -/
private def scaled (η : Param ℓ) (j : Fin ℓ) (k : ℕ) (i : Fin ℓ) : ℝ :=
  η.1 i * Real.exp (-η.2 i) * (η.2 i / η.2 j)^k

private theorem posterior_eq_scaled (j : Fin ℓ) (k : ℕ) (i : Fin ℓ)
    (hj : 0 < η.2 j) :
    posterior η k i = scaled η j k i / ∑ s, scaled η j k s := by
  let f : ℝ := η.2 j ^ k / k.factorial
  have hf : f ≠ 0 := by unfold f; positivity
  have he (s : Fin ℓ) : η.1 s * phi (η.2 s) k = scaled η j k s * f := by
    unfold phi scaled f
    rw [div_pow]
    field_simp
  unfold posterior mass
  simp_rw [he]
  rw [← Finset.sum_mul, mul_div_mul_right _ _ hf]

private theorem scaled_nonneg (hδ : 0 < δ) (h : InBox δ R η) (j : Fin ℓ) (k : ℕ) (i : Fin ℓ) :
    0 ≤ scaled η j k i := by
  unfold scaled
  have := hδ.trans_le (h.rate i)
  have := hδ.trans_le (h.rate j)
  have := hδ.trans_le (h.weight i)
  positivity

private theorem scaled_sum_ge (hδ : 0 < δ) (h : InBox δ R η) (j : Fin ℓ) (k : ℕ) :
    δ * Real.exp (-R) ≤ ∑ i, scaled η j k i := by
  refine le_trans ?_ (Finset.single_le_sum (fun i _ => scaled_nonneg hδ h j k i)
    (Finset.mem_univ j))
  rw [scaled, div_self (hδ.trans_le (h.rate j)).ne', one_pow, mul_one]
  exact mul_le_mul (h.weight j) (Real.exp_le_exp.mpr (neg_le_neg (h.rate_le j)))
    (Real.exp_pos _).le (hδ.le.trans (h.weight j))

private theorem scaled_diff (hδ : 0 < δ) (h : InBox δ R η) (h' : InBox δ R η')
    (j : Fin ℓ) (hj : ∀ i, i ≤ j) (k : ℕ) (i : Fin ℓ) :
    |scaled η j k i - scaled η' j k i| ≤ (2 + 2/δ) * dist η η' := by
  have hp : |η.1 i - η'.1 i| ≤ dist η η' := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans (le_max_left _ _)
  have hy (s : Fin ℓ) : |η.2 s - η'.2 s| ≤ dist η η' := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans (le_max_right _ _)
  have hi := hδ.trans_le (h.rate i)
  have hi' := hδ.trans_le (h'.rate i)
  have ht := hδ.trans_le (h.rate j)
  have ht' := hδ.trans_le (h'.rate j)
  have hij' : η'.2 i ≤ η'.2 j := by
    rcases (hj i).eq_or_lt with he | hl
    · rw [he]
    linarith only [h'.gap i j hl, hδ]
  have hpow : |(η.2 i/η.2 j)^k - (η'.2 i/η'.2 j)^k| ≤
      (dist η η' + dist η η')/δ := by
    rcases (hj i).eq_or_lt with he | hl
    · rw [he, div_self ht.ne', div_self ht'.ne', sub_self, abs_zero]
      positivity
    exact (ratio_pow_bound ht ht' hi.le hi'.le hδ (h.gap i j hl) hij' k).trans
      (div_le_div_of_nonneg_right (add_le_add (hy i) (hy j)) hδ.le)
  have hp0 := hδ.le.trans (h.weight i)
  have he0 := (Real.exp_pos (-η.2 i)).le
  have he1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hi.le)
  have he1' := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hi'.le)
  have hpe := (mul_unit_diff hp0 (h.weight_le i) (Real.exp_pos _).le he1').trans
    (add_le_add hp ((exp_neg_diff hi.le hi'.le).trans (hy i)))
  have hpe1 := (mul_le_of_le_one_right hp0 he1).trans (h.weight_le i)
  unfold scaled
  refine (mul_unit_diff (mul_nonneg hp0 he0) hpe1
    (pow_nonneg (div_nonneg hi'.le ht'.le) k)
    (pow_le_one₀ (div_nonneg hi'.le ht'.le) ((div_le_one ht').mpr hij'))).trans ?_
  exact (add_le_add hpe hpow).trans_eq (by ring)

/-- Appendix N, (32), posterior probabilities. Scale by the highest rate so the
last component bounds the denominator below, independently of the degree k. -/
theorem posterior_lipschitz [NeZero ℓ] (hδ : 0 < δ) (_hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η η' : Param ℓ, InBox δ R η → InBox δ R η' →
      ∀ k i, |posterior η k i - posterior η' k i| ≤ C * dist η η' := by
  let j : Fin ℓ := Finset.univ.max' Finset.univ_nonempty
  have hj (i : Fin ℓ) : i ≤ j := Finset.le_max' _ i (Finset.mem_univ i)
  let L := 2 + 2/δ
  let B := δ * Real.exp (-R)
  have hL : 0 < L := by unfold L; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨(L + (ℓ : ℝ)*L)/B, by positivity, ?_⟩
  intro η η' h h' k i
  have hw (s : Fin ℓ) : |scaled η j k s - scaled η' j k s| ≤ L * dist η η' :=
    scaled_diff hδ h h' j hj k s
  have hs : |(∑ s, scaled η j k s) - ∑ s, scaled η' j k s| ≤
      (ℓ : ℝ) * (L * dist η η') := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact (Finset.sum_le_sum (fun s _ => hw s)).trans_eq (by simp)
  rw [posterior_eq_scaled j k i (hδ.trans_le (h.rate j)),
    posterior_eq_scaled j k i (hδ.trans_le (h'.rate j))]
  have ht : B ≤ ∑ s, scaled η j k s := scaled_sum_ge hδ h j k
  have hu : B ≤ ∑ s, scaled η' j k s := scaled_sum_ge hδ h' j k
  have hi := Finset.single_le_sum (fun s _ => scaled_nonneg hδ h' j k s) (Finset.mem_univ i)
  rw [div_mul_eq_mul_div, le_div_iff₀ hB, mul_comm]
  refine (mul_le_mul_of_nonneg_right ht (abs_nonneg _)).trans ?_
  refine (ratio_bound (hB.trans_le ht) (hB.trans_le hu) (scaled_nonneg hδ h' j k i) hi).trans ?_
  exact (add_le_add (hw i) hs).trans_eq (by ring)

end GraphClustering.Degree
end
