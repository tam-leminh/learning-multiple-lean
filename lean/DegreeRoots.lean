module

public import Degree
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Tactic.FieldSimp

/-!
The two square-root bounds in Lean Lemma 17(ii), Appendix N. We sum the
Hellinger affinity of two Poisson laws exactly and contract the distance
when forgetting the mixture component. The size-biased mixture is a
one-step shift with normalized weights proportional to πᵢyᵢ.
-/

@[expose] public section
noncomputable section
open Finset Real

namespace GraphClustering.Degree

private theorem phi_total (x : ℝ) : HasSum (phi x) 1 := by
  convert (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x)) using 1
  · funext k
    simp only [phi, mul_div_assoc]
  · simp [← Real.exp_eq_exp_ℝ, ← Real.exp_add]

private theorem sqrt_power {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : √(x ^ k) = √x ^ k := by
  conv_lhs => rw [← Real.sq_sqrt hx, ← pow_mul, mul_comm, pow_mul]
  exact Real.sqrt_sq (by positivity)

private theorem phi_geometric {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    √(phi x k) * √(phi y k) =
      Real.exp (-((√x - √y) ^ 2) / 2) * phi (√x * √y) k := by
  unfold phi
  rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
    Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
    ← Real.exp_half, ← Real.exp_half, sqrt_power hx, sqrt_power hy,
    div_mul_div_comm, Real.mul_self_sqrt (by positivity), mul_pow]
  rw [show -((√x - √y) ^ 2) / 2 = -x / 2 + -y / 2 + √x * √y by
    rw [sub_sq, Real.sq_sqrt hx, Real.sq_sqrt hy]; ring,
    Real.exp_add, Real.exp_add, Real.exp_neg]
  field_simp

private theorem phi_nonnegative {x : ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ phi x k := by
  unfold phi
  positivity

private theorem weighted_component {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ha' : a ≤ 1) (hb' : b ≤ 1) (K : Finset ℕ) :
    ∑ k ∈ K, (√(a * phi x k) - √(b * phi y k)) ^ 2 ≤
      (√a - √b) ^ 2 + (√x - √y) ^ 2 := by
  let c := Real.exp (-((√x - √y) ^ 2) / 2)
  have h : HasSum (fun k => (√(a * phi x k) - √(b * phi y k)) ^ 2)
      (a * 1 + b * 1 - 2 * √a * √b * c * 1) := by
    refine (((phi_total x).mul_left a).add ((phi_total y).mul_left b) |>.sub
      ((phi_total (√x * √y)).mul_left (2 * √a * √b * c))).congr_fun ?_
    intro k
    rw [sub_sq, Real.sq_sqrt (mul_nonneg ha (phi_nonnegative hx k)),
      Real.sq_sqrt (mul_nonneg hb (phi_nonnegative hy k)), Real.sqrt_mul ha, Real.sqrt_mul hb]
    have he : √(phi x k) * √(phi y k) = c * phi (√x * √y) k := phi_geometric hx hy k
    linarith only [congrArg (fun t => 2 * √a * √b * t) he]
  apply le_trans ((h.summable.sum_le_tsum K (fun k _ => sq_nonneg _)).trans_eq h.tsum_eq)
  have hprod : √a * √b ≤ 1 :=
    (mul_le_of_le_one_left (Real.sqrt_nonneg b)
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa⟩)).trans
        (Real.sqrt_le_iff.mpr ⟨by norm_num, by simpa⟩)
  have hc : -((√x - √y) ^ 2) / 2 + 1 ≤ c := Real.add_one_le_exp _
  rw [sub_sq (√a), Real.sq_sqrt ha, Real.sq_sqrt hb]
  linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ √a * √b by positivity),
    mul_le_mul_of_nonneg_right hprod (sq_nonneg (√x - √y))]

variable {ℓ : ℕ}

private theorem root_sum_le {a b : Fin ℓ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (√(∑ i, a i) - √(∑ i, b i)) ^ 2 ≤ ∑ i, (√(a i) - √(b i)) ^ 2 := by
  rw [sub_sq, Real.sq_sqrt (sum_nonneg (fun i _ => ha i)),
    Real.sq_sqrt (sum_nonneg (fun i _ => hb i))]
  simp_rw [sub_sq, Real.sq_sqrt (ha _), Real.sq_sqrt (hb _), mul_assoc, sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  linarith only [Real.sum_sqrt_mul_sqrt_le univ ha hb]

private theorem mixture {a b x y : Fin ℓ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ha' : ∀ i, a i ≤ 1) (hb' : ∀ i, b i ≤ 1)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (K : Finset ℕ) :
    ∑ k ∈ K, (√(∑ i, a i * phi (x i) k) - √(∑ i, b i * phi (y i) k)) ^ 2 ≤
      (∑ i, (√(a i) - √(b i)) ^ 2) + ∑ i, (√(x i) - √(y i)) ^ 2 := by
  refine le_trans (sum_le_sum (fun k _ =>
    root_sum_le (fun i => mul_nonneg (ha i) (phi_nonnegative (hx i) k))
      (fun i => mul_nonneg (hb i) (phi_nonnegative (hy i) k)))) ?_
  rw [sum_comm, ← sum_add_distrib]
  exact sum_le_sum fun i _ => weighted_component (hx i) (hy i) (ha i) (hb i) (ha' i) (hb' i) K

private theorem sum_root_sq {a b : Fin ℓ → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∑ i, (√(a i) - √(b i)) ^ 2) =
      ∑ i, a i + ∑ i, b i - 2 * ∑ i, √(a i) * √(b i) := by
  simp_rw [sub_sq, Real.sq_sqrt (ha _), Real.sq_sqrt (hb _), mul_assoc, sum_add_distrib,
    sum_sub_distrib, ← mul_sum]
  ring

private theorem sum_div (f : Fin ℓ → ℝ) (A : ℝ) :
    (∑ i, f i) / A = ∑ i, f i / A := by simp_rw [div_eq_mul_inv, sum_mul]

private theorem root_normalize {a b : Fin ℓ → ℝ} {A B δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hA : ∑ i, a i = A) (hB : ∑ i, b i = B)
    (hA' : δ ≤ A) (hB' : δ ≤ B) :
    ∑ i, (√(a i / A) - √(b i / B)) ^ 2 ≤ (∑ i, (√(a i) - √(b i)) ^ 2) / δ := by
  have hA0 := hδ.trans_le hA'
  have hB0 := hδ.trans_le hB'
  have hs : δ ≤ √A * √B := by
    rw [← Real.sqrt_mul hA0.le, Real.le_sqrt hδ.le (by positivity), sq]
    exact mul_le_mul hA' hB' hδ.le hA0.le
  apply (le_div_iff₀ hδ).mpr
  refine le_trans (mul_le_mul_of_nonneg_left hs (sum_nonneg fun i _ => sq_nonneg _)) ?_
  rw [sum_root_sq (fun i => div_nonneg (ha i) hA0.le) (fun i => div_nonneg (hb i) hB0.le),
      sum_root_sq ha hb, ← sum_div, ← sum_div, hA, hB, div_self hA0.ne', div_self hB0.ne']
  simp_rw [Real.sqrt_div (ha _), Real.sqrt_div (hb _), div_mul_div_comm, ← sum_div]
  have he := div_mul_cancel₀ (∑ i, √(a i) * √(b i)) (show √A * √B ≠ 0 by positivity)
  have he' := sq_nonneg (√A - √B)
  rw [sub_sq, Real.sq_sqrt hA0.le, Real.sq_sqrt hB0.le] at he'
  linarith only [he, he']

private theorem root_coord {a b δ d : ℝ} (hδ : 0 < δ) (ha : δ ≤ a) (hb : δ ≤ b)
    (hd : dist a b ≤ d) :
    (√a - √b) ^ 2 ≤ d ^ 2 / δ := by
  have ha' := hδ.trans_le ha
  have hb' := hδ.trans_le hb
  have hs : δ ≤ (√a + √b) ^ 2 :=
    ha.trans ((Real.sq_sqrt ha'.le).symm.le.trans
      (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _))
  rw [Real.dist_eq] at hd
  rw [le_div_iff₀ hδ]
  calc
    _ ≤ (√a - √b) ^ 2 * (√a + √b) ^ 2 :=
      mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = |a - b| ^ 2 := by rw [← mul_pow, mul_comm, ← sq_sub_sq, Real.sq_sqrt ha'.le,
      Real.sq_sqrt hb'.le, sq_abs]
    _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hd _

private theorem root_product {a b x y R u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ R)
    (hab : (√a - √b) ^ 2 ≤ u) (hxy : (√x - √y) ^ 2 ≤ u) :
    (√(a * x) - √(b * y)) ^ 2 ≤ 2 * (R + 1) * u := by
  have h1 := mul_le_mul hab hx' hx ((sq_nonneg _).trans hab)
  have h2 := mul_le_mul hxy hb' hb ((sq_nonneg _).trans hxy)
  have hs : ∀ p q : ℝ, (p + q) ^ 2 ≤ 2 * (p ^ 2 + q ^ 2) := by
    intro p q
    linarith only [sq_nonneg (p - q)]
  rw [Real.sqrt_mul ha, Real.sqrt_mul hb, show √a * √x - √b * √y =
      (√a - √b) * √x + (√x - √y) * √b by ring]
  refine (hs _ _).trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hb]
  linarith only [h1, h2]

private theorem sizeMass_shift (η : Param ℓ) (k : ℕ) :
    sizeMass η (k + 1) = ∑ i, (η.1 i * η.2 i / mean η) * phi (η.2 i) k := by
  rw [sizeMass, mass, mul_sum, sum_div]
  refine sum_congr rfl ?_
  intro i _
  rw [phi, phi, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hp : 0 < (↑(k + 1) : ℝ) := by positivity
  rw [div_mul_eq_mul_div]
  congr 1
  field_simp

variable {δ R : ℝ}

private theorem rates_bounds (hδ : 0 < δ) {η : Param ℓ} (h : InBox δ R η) :
    δ ≤ mean η ∧ (∀ i, 0 ≤ η.1 i * η.2 i) ∧ (∀ i, 0 ≤ η.1 i * η.2 i / mean η) ∧
    ∀ i, η.1 i * η.2 i / mean η ≤ 1 := by
  have hpos (i : Fin ℓ) := hδ.le.trans (h.weight i)
  have hmul (i : Fin ℓ) := mul_nonneg (hpos i) (hδ.le.trans (h.rate i))
  have hm : δ ≤ mean η := by
    simpa [mean, ← sum_mul, h.total] using sum_le_sum (s := univ)
      (fun i _ => mul_le_mul_of_nonneg_left (h.rate i) (hpos i))
  have hm' := hδ.trans_le hm
  refine ⟨hm, hmul, fun i => div_nonneg (hmul i) hm'.le, fun i => (div_le_one hm').mpr ?_⟩
  exact single_le_sum (f := fun j => η.1 j * η.2 j) (fun j _ => hmul j) (mem_univ i)

private theorem fin_limit {f : Fin ℓ → ℝ} {u : ℝ} (h : ∀ i, f i ≤ u) :
    (∑ i, f i) ≤ ℓ * u := by
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

private theorem size_mass_range (hδ : 0 < δ) {η η' : Param ℓ}
    (h : InBox δ R η) (h' : InBox δ R η')
    (hw : ∀ i, (√(η.1 i) - √(η'.1 i)) ^ 2 ≤ dist η η' ^ 2 / δ)
    (hy : ∀ i, (√(η.2 i) - √(η'.2 i)) ^ 2 ≤ dist η η' ^ 2 / δ)
    (n : ℕ) :
    ∑ k ∈ range (n + 1), (√(sizeMass η k) - √(sizeMass η' k)) ^ 2 ≤
      (ℓ : ℝ) * (2 * (R + 1) * (dist η η' ^ 2 / δ)) / δ + ℓ * (dist η η' ^ 2 / δ) := by
  obtain ⟨hm, hu, hv, hv'⟩ := rates_bounds hδ h
  obtain ⟨hm', hu', hw1, hw2⟩ := rates_bounds hδ h'
  rw [sum_range_succ']
  have zero (z : Param ℓ) : sizeMass z 0 = 0 := by simp [sizeMass]
  simp only [zero, Real.sqrt_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, sizeMass_shift]
  refine (mixture hv hw1 hv' hw2 (fun i => hδ.le.trans (h.rate i))
    (fun i => hδ.le.trans (h'.rate i)) (range n)).trans ?_
  refine add_le_add ((root_normalize hδ hu hu' rfl rfl hm hm').trans ?_) (fin_limit hy)
  apply div_le_div_of_nonneg_right _ hδ.le
  exact fin_limit fun i => root_product (hδ.le.trans (h.weight i)) (hδ.le.trans (h'.weight i))
    (h'.weight_le i) (hδ.le.trans (h.rate i)) (h.rate_le i) (hw i) (hy i)

private theorem roots_finite (hδ : 0 < δ) {η η' : Param ℓ}
    (h : InBox δ R η) (h' : InBox δ R η') :
    (∀ K : Finset ℕ, ∑ k ∈ K, (√(mass η k) - √(mass η' k)) ^ 2 ≤
      (2 * ℓ / δ) * dist η η' ^ 2) ∧
    ∀ K : Finset ℕ, ∑ k ∈ K, (√(sizeMass η k) - √(sizeMass η' k)) ^ 2 ≤
      (2 * ℓ * (R + 1) / δ ^ 2 + ℓ / δ) * dist η η' ^ 2 := by
  have hw (i : Fin ℓ) : (√(η.1 i) - √(η'.1 i)) ^ 2 ≤ dist η η' ^ 2 / δ := by
    apply root_coord hδ (h.weight i) (h'.weight i)
    rw [Prod.dist_eq]
    exact (dist_le_pi_dist η.1 η'.1 i).trans (le_max_left _ _)
  have hy (i : Fin ℓ) : (√(η.2 i) - √(η'.2 i)) ^ 2 ≤ dist η η' ^ 2 / δ := by
    apply root_coord hδ (h.rate i) (h'.rate i)
    rw [Prod.dist_eq]
    exact (dist_le_pi_dist η.2 η'.2 i).trans (le_max_right _ _)
  constructor
  · intro K
    have hk := mixture (fun i => hδ.le.trans (h.weight i)) (fun i => hδ.le.trans (h'.weight i))
      h.weight_le h'.weight_le (fun i => hδ.le.trans (h.rate i))
      (fun i => hδ.le.trans (h'.rate i)) K
    refine (hk.trans (add_le_add (fin_limit hw) (fin_limit hy))).trans_eq ?_
    ring
  · intro K
    refine (sum_le_sum_of_subset_of_nonneg K.subset_range_sup_succ
      (fun _ _ _ => sq_nonneg _)).trans ?_
    refine (size_mass_range hδ h h' hw hy (K.sup id)).trans_eq ?_
    ring

/-- Both infinite sums in the square-root norms converge. -/
theorem roots_summable (hδ : 0 < δ) {η η' : Param ℓ}
    (h : InBox δ R η) (h' : InBox δ R η') :
    Summable (fun k => (√(mass η k) - √(mass η' k)) ^ 2) ∧
    Summable (fun k => (√(sizeMass η k) - √(sizeMass η' k)) ^ 2) := by
  obtain ⟨hm, hs⟩ := roots_finite hδ h h'
  exact ⟨summable_of_sum_le (fun k => sq_nonneg _) hm,
    summable_of_sum_le (fun k => sq_nonneg _) hs⟩

private theorem square_sum_bound {f : ℕ → ℝ} {C d : ℝ}
    (hC : 0 ≤ C) (hd : 0 ≤ d) (h : ∀ K : Finset ℕ, ∑ k ∈ K, f k ^ 2 ≤ C * d ^ 2) :
    √(∑' k, f k ^ 2) ≤ √C * d := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt hC]
  exact Real.tsum_le_of_sum_le (fun k => sq_nonneg _) h

/-- The ordinary and size-biased degree laws satisfy the first two terms of (32). -/
theorem roots_lipschitz [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ η η' : Param ℓ, InBox δ R η → InBox δ R η' →
      √(∑' k, (√(mass η k) - √(mass η' k)) ^ 2) +
      √(∑' k, (√(sizeMass η k) - √(sizeMass η' k)) ^ 2) ≤ C * dist η η' := by
  have hR' := hδ.trans_le hR
  have hl := NeZero.pos ℓ
  refine ⟨√(2 * ℓ / δ) + √(2 * ℓ * (R + 1) / δ ^ 2 + ℓ / δ), by positivity, ?_⟩
  intro η η' h h'
  rw [add_mul]
  obtain ⟨hm, hs⟩ := roots_finite hδ h h'
  exact add_le_add (square_sum_bound (by positivity) dist_nonneg hm)
    (square_sum_bound (by positivity) dist_nonneg hs)

end GraphClustering.Degree

end
