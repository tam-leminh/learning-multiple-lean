module

public import ReferenceFactor

/-! A uniform pairing prefactor by induction on the number of edges. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}


theorem exp_fraction {x : ℝ} (hx : 0 ≤ x) : (2-x)*exp x ≤ 2+x := by
  let f := fun t => 2+t-(2-t)*exp t
  let f' := fun t => 1-(-1*exp t+(2-t)*exp t)
  have hm : Monotone f := by
    refine monotone_of_hasDerivAt_nonneg (f' := f') (fun t => ?_) (fun t => ?_)
    · exact ((hasDerivAt_id' t).const_add 2).sub
        (((hasDerivAt_id' t).const_sub 2).mul (hasDerivAt_exp t))
    · have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-t)) (exp_pos t).le
      rw [← exp_add,neg_add_cancel,exp_zero] at h
      change (0:ℝ) ≤ f' t
      unfold f'
      linarith
  have h := hm hx
  simp [f] at h
  linarith

theorem exp_odd (hm : 0 < m) :
    (2*(m:ℝ)-1)^m * exp 1 ≤ (2*(m:ℝ)+1)^m := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  have he := mul_le_mul_of_nonneg_left (exp_fraction (by positivity : (0:ℝ) ≤ 1/m))
    (by positivity : (0:ℝ) ≤ m)
  have hh : (2*(m:ℝ)-1) * exp (1/m) ≤ 2*m+1 := by
    field_simp at he
    linarith
  have ht := pow_le_pow_left₀ (mul_nonneg (by linarith : (0:ℝ) ≤ 2*m-1) (exp_pos _).le) hh m
  rwa [mul_pow,← exp_natCast_mul,mul_one_div_cancel (by positivity)] at ht

theorem matchings_pos (m : ℕ) : 0 < matchings m := by unfold matchings; positivity

theorem matchings_succ (m : ℕ) :
    matchings (m+1) = (2*(m:ℝ)+1)*matchings m := by
  rw [matchings,matchings,show 2*(m+1) = 2*m+1+1 by omega,Nat.factorial_succ,
    Nat.factorial_succ (2*m),Nat.factorial_succ m,pow_succ]
  push_cast
  have hp : (0:ℝ) < m+1 := by positivity
  field_simp
  ring

theorem odd_bnd (m : ℕ) :
    matchings m * exp m ≤ (2*(m:ℝ)-1)^m * exp 1 := by
  induction m with
  | zero => simp [matchings]
  | succ m ih =>
    rw [matchings_succ,Nat.cast_add,Nat.cast_one,exp_add,show (2:ℝ)*(m+1)-1 =
      2*m+1 by ring,pow_succ']
    have he : matchings m * exp m ≤ (2*(m:ℝ)+1)^m := by
      by_cases h : m = 0
      · simp [h,matchings]
      · exact ih.trans (exp_odd (Nat.pos_of_ne_zero h))
    rw [← mul_assoc,mul_assoc (2*(m:ℝ)+1) (matchings m)]
    gcongr

theorem matchings_bnd (m : ℕ) :
    matchings m ≤ (2*(m:ℝ))^m * exp (1-m) := by
  rw [exp_sub,← mul_div_assoc,le_div_iff₀ (exp_pos _)]
  by_cases hm : m = 0
  · simpa [hm] using odd_bnd m
  have hp : (1:ℝ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm
  refine (odd_bnd m).trans ?_
  gcongr <;> linarith

theorem matchings_scaled {a : ℝ} (ha : 0 < a) (m : ℕ) (C : ℝ) :
    matchings m * exp (a/2+C) / a^m ≤ exp (1+C+(2*m-a)^2/(2*a)) := by
  have hx : 2*(m:ℝ) / a ≤ exp (2*m/a-1) := by
    simpa only [sub_add_cancel] using add_one_le_exp (2*(m:ℝ)/a-1)
  calc
    _ ≤ (2*(m:ℝ))^m * exp (1-m) * exp (a/2+C) / a^m := by
      gcongr; exact matchings_bnd m
    _ = (2*(m:ℝ)/a)^m * (exp (1-m) * exp (a/2+C)) := by rw [div_pow]; ring
    _ ≤ (exp (2*m/a-1))^m * (exp (1-m) * exp (a/2+C)) := by gcongr
    _ = _ := by
      rw [← exp_natCast_mul,← exp_add,← exp_add]
      congr 1
      field_simp
      ring

theorem matchings_window {D δ K C : ℝ} (hn : 0 < n) (hd : 0 < δ) (hD : δ ≤ D)
    (hs : |2*(m:ℝ)-n*D| ≤ K*√n) :
    matchings m * exp (D*n/2+C) / (D*n)^m ≤ exp (1+C+K^2/(2*δ)) := by
  have hp := hd.trans_le hD
  refine (matchings_scaled (by positivity) m C).trans (exp_le_exp.mpr ?_)
  apply add_le_add_right
  rw [mul_comm D (n:ℝ)]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at ht
  refine (div_le_div_of_nonneg_right ht (by positivity)).trans ?_
  calc
    _ = K^2/(2*D) := by field_simp
    _ ≤ _ := by gcongr

end GraphClustering.Reference
end
