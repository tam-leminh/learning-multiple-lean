module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Appendix N, Step 3. Summing the local pattern counts and embedding
costs for an arbitrary fixed number of paths and growing cutoff. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Finset Filter Real
open scoped Topology

namespace GraphClustering.Path
variable {K r n L : ℕ} {B C q : ℝ}

private def poly (C : ℝ) (r t : ℕ) : ℝ := C * (C * (1 + t)) ^ r

/-- A single summable majorant for all n, even after multiplying the
cyclic part by n. The extra polynomial pays for the first cycle. -/
private def major (C q : ℝ) (r : ℕ) (p : ℕ × ℕ) : ℝ :=
  2 * poly C r p.1 ^ 2 * q ^ p.1 * (1 / 2) ^ p.2

private theorem major_summable (hq : 0 < q) (hq1 : q < 1) (C : ℝ) (r : ℕ) :
    Summable (major C q r) := by
  have hs := summable_pow_mul_geometric_of_norm_lt_one (r * 2)
    (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hq]; exact hq1)
  have hm : Summable (fun t : ℕ => 2 * poly C r t ^ 2 * q ^ t) := by
    have hshift := (summable_nat_add_iff 1).mpr hs
    refine ((hshift.div_const q).mul_left (2 * C^2 * (C^r)^2)).congr ?_
    intro t
    simp only [poly, Nat.cast_add, Nat.cast_one, pow_succ q, pow_mul, mul_pow]
    field_simp
    ring
  exact hm.mul_of_nonneg (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) (fun _ => by positivity) (fun _ => by positivity)

private theorem ratio_small (hC : 1 ≤ C) (hB : 0 < B) (hB1 : B < 1) (K r : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ L : ℕ, (1 < L → 1 < n * B ^ (3 * (L-1))) →
      ∀ t : ℕ, t ≤ K * L → poly C r t / n ≤ 1 / 2 := by
  let c := 1 / (-3 * log B)
  have hb : 0 < -3 * log B := mul_pos_of_neg_of_neg (by norm_num) (log_neg hB hB1)
  have hc : 0 ≤ c := by unfold c; positivity
  let A := 1 + K * (1 + c)
  have hC0 := zero_lt_one.trans_le hC
  have ht : Tendsto (fun n : ℕ => log n ^ r / n) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, one_mul, add_zero] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim := ht.const_mul (C * (C * A) ^ r)
  rw [mul_zero] at hlim
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds
      (by norm_num : (0:ℝ) < 1/2)),
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
        (eventually_ge_atTop 1)] with n hn hsmall hlog
  intro L hL t ht
  have hlog' : 1 ≤ log n := hlog
  have hl : (L:ℝ) ≤ (1+c) * log n := by
    rw [add_mul, one_mul]
    by_cases h : 1 < L
    · have hx := log_pos (hL h)
      rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, Nat.cast_ofNat] at hx
      apply sub_le_iff_le_add'.mp
      unfold c
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hb]
      linarith only [hx, mul_le_mul_of_nonneg_right hlog' hb.le]
    · exact (show (L:ℝ) ≤ 1 by exact_mod_cast le_of_not_gt h).trans
        (hlog'.trans (le_add_of_nonneg_right (mul_nonneg hc (zero_le_one.trans hlog'))))
  have hT : 1 + (t:ℝ) ≤ A * log n := by
    unfold A
    rw [add_mul, one_mul, mul_assoc]
    exact add_le_add hlog' ((show (t:ℝ) ≤ K * (L:ℝ) by exact_mod_cast ht).trans
      (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg K)))
  change C * (C * A) ^ r * (log n ^ r / n) ≤ 1 / 2 at hsmall
  rw [← mul_div_assoc, mul_assoc, ← mul_pow, mul_assoc C A] at hsmall
  exact le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (by positivity) (mul_le_mul_of_nonneg_left hT hC0.le) r) hC0.le) (Nat.cast_nonneg _)) hsmall


private theorem base_root (hB : 0 < B) (hB1 : B < 1) (hK : 0 < K) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ B = q ^ K := by
  refine ⟨B ^ (1 / (K : ℝ)), by positivity, rpow_lt_one hB.le hB1 (by positivity), ?_⟩
  rw [← rpow_mul_natCast hB.le, div_mul_cancel₀ _ (by positivity), Real.rpow_one]

private def surcharge (n g : ℕ) : ℝ := if g = 0 then 1 else n

private theorem geometry (hn : 0 < n) {P : ℝ} (hP : 1 ≤ P) (h : P / n ≤ 1 / 2)
    (g : ℕ) :
    surcharge n g * (P ^ (g+1) / n ^ g) ≤ 2 * P ^ 2 * (1/2)^g := by
  have hp := zero_lt_one.trans_le hP
  cases g with
  | zero =>
    simp [surcharge]
    nlinarith only [hP, sq_nonneg (P-1)]
  | succ g =>
    calc
      _ = P^2 * (P / n)^g := by
        rw [surcharge, ite_eq_right (Nat.succ_ne_zero _), div_pow, pow_succ, pow_succ, pow_succ]
        field_simp
      _ ≤ P^2 * (1/2)^g := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h _) (sq_nonneg _)
      _ = _ := by rw [pow_succ]; ring

private theorem local_major (hn : 0 < n) (hC : 1 ≤ C) (hq : 0 < q) {t : ℕ}
    (h : poly C r t / n ≤ 1/2) (g : ℕ) :
    (C * (1+t)) ^ (r*(g+1)) *
      (surcharge n g * (C ^ (g+1) * (1 / (n:ℝ)^g) * q^t)) ≤ major C q r (t,g) := by
  have hP : 1 ≤ poly C r t :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀
      (one_le_mul_of_one_le_of_one_le hC (le_add_of_nonneg_right (Nat.cast_nonneg _))))
  apply le_trans _ (mul_le_mul_of_nonneg_right (geometry hn hP h g) (pow_nonneg hq.le t)
    |>.trans_eq (show 2 * poly C r t ^ 2 * (1/2)^g * q^t = major C q r (t,g) by
      unfold major; ring))
  rw [pow_mul, poly, mul_pow C _ (g+1)]
  exact le_of_eq (by ring)

variable {ι : Type*} {s : Finset ι} {T E G : ι → ℕ}

/-- T counts traversals, E counts distinct edges, and G counts cycles.
K is the number of simple paths allowed across all walks in the product.
In particular, K = j*k for k copies of a form of order j. -/
structure PatternCounts (C : ℝ) (r K L : ℕ) (s : Finset ι) (T E G : ι → ℕ) : Prop where
  cutoff : ∀ i ∈ s, T i ≤ K * L
  covered : ∀ i ∈ s, T i ≤ K * E i
  count : ∀ t g : ℕ, ((s.filter fun i => T i = t ∧ G i = g).card : ℝ) ≤
    (C * (1+t)) ^ (r*(g+1))

private theorem pattern_sum_major (hn : 0 < n) (hC : 1 ≤ C) (hq : 0 < q) (hq1 : q < 1)
    (hroot : B = q ^ K) (hratio : ∀ t : ℕ, t ≤ K * L → poly C r t / n ≤ 1/2)
    (hc : PatternCounts C r K L s T E G) {w : ι → ℝ}
    (hw : ∀ i ∈ s, |w i| ≤ C ^ (G i + 1) * (1 / (n : ℝ) ^ G i) * B ^ E i) :
    ∑ i ∈ s, surcharge n (G i) * |w i| ≤ ∑' p, major C q r p := by
  let key (i : ι) := (T i, G i)
  have hmem : ∀ i ∈ s, key i ∈ s.image key := fun _ hi => mem_image_of_mem key hi
  rw [← sum_fiberwise_of_maps_to hmem]
  refine le_trans (b := ∑ p ∈ s.image key, major C q r p) ?_
    ((major_summable hq hq1 C r).sum_le_tsum _ (fun p _ => by unfold major; positivity))
  apply sum_le_sum
  rintro ⟨t,g⟩ hp
  obtain ⟨u, hu, heq⟩ := mem_image.mp hp
  have ht : t ≤ K * L := (congrArg Prod.fst heq : T u = t).symm.le.trans (hc.cutoff u hu)
  have hp := zero_lt_one.trans_le hC
  have hn' : 0 ≤ surcharge n g := by unfold surcharge; split <;> positivity
  simp only [key, Prod.mk.injEq]
  refine le_trans ?_ (local_major hn hC hq (hratio t ht) g)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hc.count t g) (by positivity))
  rw [← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro i hi
  obtain ⟨hi, ht', hg⟩ := mem_filter.mp hi
  rw [hg]
  apply mul_le_mul_of_nonneg_left _ hn'
  apply (hw i hi).trans
  rw [hg, hroot, ← pow_mul, ← ht']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq.le hq1.le (hc.covered i hi))
    (by positivity)


/-- The local estimates for a rooted walk product imply a summable
bound uniform in the size, the cutoff and the entire pattern family.
For an unrooted product apply this after one division by n.
The cutoff hypothesis is exactly the preceding-length test in
`Color.previousFails`, so the manuscript's minimum length qualifies. -/
theorem pattern_bounds (hB : 0 < B) (hB1 : B < 1) (hC : 1 ≤ C)
    (hK : 0 < K) (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ L : ℕ, (1 < L → 1 < n * B ^ (3 * (L-1))) →
      ∀ {ι : Type*} {s : Finset ι} {T E G : ι → ℕ}, PatternCounts C r K L s T E G →
      ∀ w : ι → ℝ, (∀ i ∈ s, |w i| ≤ C ^ (G i + 1) * (1 / (n:ℝ) ^ G i) * B ^ E i) →
        (∑ i ∈ s, |w i|) ≤ D ∧ (∑ i ∈ s with 0 < G i, |w i|) ≤ D / n := by
  obtain ⟨q, hq, hq1, hroot⟩ := base_root hB hB1 hK
  refine ⟨max 1 (∑' p, major C q r p), le_max_left _ _, ?_⟩
  filter_upwards [ratio_small hC hB hB1 K r, eventually_gt_atTop 0] with n hratio hn
  intro L hL ι s T E G hc w hw
  have h := pattern_sum_major hn hC hq hq1 hroot (hratio L hL) hc hw
  constructor
  · refine le_trans (sum_le_sum ?_) (h.trans (le_max_right _ _))
    intro i _
    apply le_mul_of_one_le_left (abs_nonneg _)
    unfold surcharge
    split
    · exact le_rfl
    · exact_mod_cast hn
  · rw [le_div_iff₀ (by positivity : (0:ℝ) < n), sum_mul, sum_filter]
    refine le_trans (sum_le_sum ?_) (h.trans (le_max_right _ _))
    intro i _
    by_cases hg : 0 < G i
    · rw [ite_eq_left hg, surcharge, ite_eq_right hg.ne']
      exact (mul_comm _ _).le
    · simp only [surcharge, Nat.eq_zero_of_not_pos hg, ite_true, one_mul]
      exact abs_nonneg _

/-- Unnormalized embedding estimates for the mean and the moments after
deleting a fixed vertex. The root saves one power of n. -/
def PatternCost (B C : ℝ) (n : ℕ) (z : ℝ) (s : Finset ι)
    (E G : ι → ℕ) (w : ι → ℝ) : Prop :=
  ∀ i ∈ s, |w i| ≤ C ^ (G i + 1) * (z / (n:ℝ) ^ G i) * B ^ E i

/-- Equation (44) from the per-pattern count and embedding bounds (43).
The two conclusions apply independently to the one-walk and rooted
k-walk expansions. In the second case k = 2b gives the even moment
input to the deletion concentration bound. -/
theorem pattern_moments (hB : 0 < B) (hB1 : B < 1) (hC : 1 ≤ C)
    (hK : 0 < K) (r : ℕ) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ∀ L : ℕ, (1 < L → 1 < n * B ^ (3 * (L-1))) →
      ∀ {ι : Type*} {s : Finset ι} {T E G : ι → ℕ}, PatternCounts C r K L s T E G →
      ∀ w : ι → ℝ,
        (PatternCost B C n n s E G w →
          |(∑ i ∈ s, w i) / n| ≤ D ∧ |(∑ i ∈ s with 0 < G i, w i) / n| ≤ D / n) ∧
        (PatternCost B C n 1 s E G w → ∀ k : ℕ,
          |(∑ i ∈ s, w i) / (n:ℝ)^k| ≤ D / (n:ℝ)^k ∧
          ∀ x : ℝ, 0 < k → 0 ≤ x → x^k = (∑ i ∈ s, w i) / (n:ℝ)^k → x ≤ D / n) := by
  obtain ⟨D, hD, hbound⟩ := pattern_bounds hB hB1 hC hK r
  refine ⟨D, hD, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop 0] with n h hn
  intro L hL ι s T E G hc w
  have hn' : 0 < (n:ℝ) := by positivity
  constructor
  · intro hw
    have hw' : PatternCost B C n 1 s E G (fun i => w i / n) := by
      intro i hi
      rw [abs_div, abs_of_pos hn']
      refine (div_le_div_of_nonneg_right (hw i hi) hn'.le).trans_eq ?_
      field_simp
    obtain ⟨hs, hc'⟩ := h L hL hc _ hw'
    have norm_sum (a : Finset ι) : (∑ i ∈ a, w i) / (n:ℝ) = ∑ i ∈ a, w i / (n:ℝ) := by
      simp only [div_eq_mul_inv, sum_mul]
    rw [norm_sum, norm_sum]
    exact ⟨(abs_sum_le_sum_abs _ _).trans hs, (abs_sum_le_sum_abs _ _).trans hc'⟩
  · intro hw k
    have hs := (abs_sum_le_sum_abs _ _).trans (h L hL hc w hw).1
    have hm : |(∑ i ∈ s, w i) / (n:ℝ)^k| ≤ D / (n:ℝ)^k := by
      rw [abs_div, abs_of_pos (pow_pos hn' _)]
      exact div_le_div_of_nonneg_right hs (by positivity)
    refine ⟨hm, ?_⟩
    intro x hk hx he
    apply (pow_le_pow_iff_left₀ hx (div_nonneg (zero_le_one.trans hD) hn'.le) hk.ne').mp
    rw [div_pow, he]
    exact ((le_abs_self _).trans hm).trans (div_le_div_of_nonneg_right
      (by simpa using pow_le_pow_right₀ hD (show 1 ≤ k from hk)) (by positivity))

end GraphClustering.Path
end
