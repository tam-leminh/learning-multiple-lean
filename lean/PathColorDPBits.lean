module

public import UniformBinary

/-! Appendix N, Step 7. Rejection sampling with T independent binary words
per vertex. A fixed bijection encodes accepted colors and rejected words.
The actual sampler returns zero when all attempts fail. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.Path.Color

variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}


def wordCode (j : ℕ) : Word j ≃ Fin (j+1) ⊕ Fin (extra j) :=
  UniformBits.wordCode j

def firstColor (z : Word j) (d : Fin (j+1)) : Fin (j+1) :=
  Sum.elim id (fun _ => d) (wordCode j z)

def draw : {T : ℕ} → Trial j T → Fin (j+1) → Fin (j+1)
  | 0, _, d => d
  | _+1, z, d => firstColor (z 0) (draw (Fin.tail z) d)

def reject (z : Word j) : ℝ :=
  Sum.elim (fun _ => 0) (fun _ => 1) (wordCode j z)

def miss (z : Trial j T) : ℝ := ∏ i, reject (z i)

def bitDraws (z : Bits n L R T) : Draws n L R :=
  fun k i v => draw (z k i v) 0

theorem reject_le (j : ℕ) : avg (reject (j := j)) ≤ 2⁻¹ := by
  let f : Fin (j+1) ⊕ Fin (extra j) → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
  change avg (fun z => f (wordCode j z)) ≤ _
  rw [avg_equiv, avg, Fintype.sum_sum_type, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  simp only [f, Sum.elim_inl, Sum.elim_inr, sum_const_zero, zero_add, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  rw [div_le_iff₀ (by positivity)]
  have h : (extra j:ℝ) ≤ j+1 := by exact_mod_cast extra_le j
  linarith

theorem reject_nonneg (z : Word j) : 0 ≤ reject z := by
  unfold reject
  cases wordCode j z <;> simp

theorem miss_nonneg (z : Trial j T) : 0 ≤ miss z :=
  prod_nonneg fun _ _ => reject_nonneg _

theorem miss_step (z : Trial j (T+1)) : miss z = reject (z 0) * miss (Fin.tail z) :=
  Fin.prod_univ_succ _

theorem miss_avg (j T : ℕ) : avg (miss (j := j) (T := T)) ≤ (2⁻¹:ℝ)^T := by
  induction T with
  | zero =>
    have he : (miss : Trial j 0 → ℝ) = fun _ => 1 := by ext z; simp [miss]
    rw [he, avg_const, pow_zero]
  | succ T ih =>
    let e := Fin.consEquiv (n := T) (fun _ => Word j)
    rw [← avg_equiv e, avg_prod]
    have he (a : Word j) :
        avg (fun z : Trial j T => miss (e (a,z))) = reject a * avg (miss (j := j) (T := T)) := by
      simp only [miss_step, e, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons]
      simp_rw [mul_comm (reject a), avg_mul]
    simp_rw [he]
    rw [avg_mul, pow_succ']
    exact mul_le_mul (reject_le _) ih
      (div_nonneg (sum_nonneg fun _ _ => miss_nonneg _) (Nat.cast_nonneg _)) (by positivity)

theorem draw_ne (z : Trial j T) (a b : Fin (j+1)) (h : draw z a ≠ draw z b) :
    miss z = 1 := by
  induction T with
  | zero => simp [miss]
  | succ T ih =>
    rw [miss_step]
    rw [draw, draw, firstColor, firstColor] at h
    unfold reject
    cases hc : wordCode j (z 0) with
    | inl i => simp [hc] at h
    | inr i =>
      simp [hc] at h
      simpa using ih (Fin.tail z) h

end GraphClustering.Path.Color
end
