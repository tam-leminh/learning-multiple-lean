module

public import PathSwapAverage

/-! Appendix N, Lean Lemma 18, Steps 4–5. Truncation at log n for all vertices
simultaneously and for both population degree distributions. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Path

open Degree Finset Filter

variable {ℓ n : ℕ} {δ R τ : ℝ} {η : Param ℓ}

def degreeCutoff (n : ℕ) : ℕ := ⌊Real.log n⌋₊

def degreeFailure (g : Graph n) : ℝ :=
  if ∃ i, degreeCutoff n < degree g i then 1 else 0

private theorem factorial_bound {y : ℝ} (hn : 0 < n) (hy : 0 ≤ y)
    (hyR : y ≤ R) (hR : R ≤ (n : ℝ)) (k : ℕ) :
    ((n-1).choose k : ℝ) * (y/n)^k * (1-y/n)^(n-1-k) ≤ R^k / k.factorial := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h1 : y/n ≤ 1 := (div_le_one hn').mpr (hyR.trans hR)
  have h2 : ((n-1).descFactorial k : ℝ) / (n : ℝ)^k ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (Nat.descFactorial_le_pow (n-1) k).trans
      (Nat.pow_le_pow_left (Nat.sub_le n 1) k)
  refine (mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (sub_nonneg.mpr h1) (sub_le_self 1 (by positivity)))).trans ?_
  calc
    _ = y^k / k.factorial * (((n-1).descFactorial k : ℝ) / (n : ℝ)^k) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, div_pow]
      field_simp
    _ ≤ y^k / k.factorial := mul_le_of_le_one_right (by positivity) h2
    _ ≤ _ := div_le_div_of_nonneg_right (pow_le_pow_left₀ hy hyR k) (by positivity)

private theorem vertex_expansion (η : Param ℓ) (τ : ℝ) (i : Fin n) (t : ℝ) :
    HasSum (fun k : ℕ => graphAvg η τ (fun g => if degree g i = k then 1 else 0) *
      Real.exp (t * k)) (graphAvg η τ (fun g => Real.exp (t * degree g i))) := by
  unfold graphAvg edgeAvg
  simp only [sum_mul, mul_assoc]
  refine hasSum_sum fun x _ => (hasSum_sum fun g _ => HasSum.mul_left _ ?_).mul_left _
  refine (hasSum_ite_eq' (degree g i) (Real.exp (t * degree g i))).congr_fun fun k => ?_
  by_cases h : degree g i = k <;> simp [h]

private theorem weighted_series (R t : ℝ) :
    HasSum (fun k : ℕ => R^k / k.factorial * Real.exp (t * k))
      (Real.exp (R * Real.exp t)) := by
  have hs := NormedSpace.expSeries_div_hasSum_exp (R * Real.exp t)
  rw [← Real.exp_eq_exp_ℝ] at hs
  refine hs.congr_fun fun k => ?_
  rw [mul_comm t, Real.exp_natCast_mul, mul_pow, div_mul_eq_mul_div]

private theorem weighted_series_first (R t : ℝ) :
    HasSum (fun k : ℕ => k * (R^k / k.factorial * Real.exp (t * k)))
      (Real.exp (R * Real.exp t) * (R * Real.exp t)) := by
  let y := R * Real.exp t
  refine ((phi_first_hasSum y).mul_left (Real.exp y)).congr_fun fun k => ?_
  rw [mul_left_comm (Real.exp y), phi, ← mul_div_assoc, ← mul_assoc (Real.exp y), ← Real.exp_add,
    add_neg_cancel, Real.exp_zero, one_mul]
  unfold y
  rw [mul_comm t, Real.exp_natCast_mul, mul_pow, div_mul_eq_mul_div]

/-- All positive exponential moments are uniformly bounded, directly from the
mixture of binomial laws of a vertex degree. -/
theorem degree_exp (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ) (hR : R ≤ (n : ℝ))
    (i : Fin n) (t : ℝ) :
    graphAvg η τ (fun g => Real.exp (t * degree g i)) ≤ Real.exp (R * Real.exp t) := by
  refine hasSum_le ?_ (vertex_expansion η τ i t) (weighted_series R t)
  intro k
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [graph_degree_mass hδ hη]
  refine (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (factorial_bound (Fin.pos i) (hδ.le.trans (hη.rate j)) (hη.rate_le j) hR k)
    (hδ.le.trans (hη.weight j))).trans_eq ?_
  rw [← sum_mul, hη.total, one_mul]

private theorem mass_bound (hδ : 0 < δ) (hη : InBox δ R η) (k : ℕ) :
    mass η k ≤ R^k / k.factorial := by
  have hu (j : Fin ℓ) : phi (η.2 j) k ≤ R^k / k.factorial := by
    have h := hδ.le.trans (hη.rate j)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact (mul_le_of_le_one_left (pow_nonneg h k)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h))).trans (pow_le_pow_left₀ h (hη.rate_le j) k)
  refine (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (hu j) (hδ.le.trans (hη.weight j))).trans_eq ?_
  rw [← sum_mul, hη.total, one_mul]

theorem mass_exp [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (t : ℝ) :
    Summable (fun k => mass η k * Real.exp (t * k)) ∧
      (∑' k, mass η k * Real.exp (t * k)) ≤ Real.exp (R * Real.exp t) := by
  have hu (k : ℕ) : mass η k * Real.exp (t * k) ≤ R^k / k.factorial * Real.exp (t * k) :=
    mul_le_mul_of_nonneg_right (mass_bound hδ hη k) (Real.exp_pos _).le
  have hs := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (mass_pos hδ hη k).le (Real.exp_pos _).le)
    hu (weighted_series R t).summable
  exact ⟨hs, hasSum_le hu hs.hasSum (weighted_series R t)⟩

theorem sizeMass_exp [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (t : ℝ) :
    Summable (fun k => sizeMass η k * Real.exp (t * k)) ∧
      (∑' k, sizeMass η k * Real.exp (t * k)) ≤
        Real.exp (R * Real.exp t) * (R * Real.exp t) / δ := by
  have hm : δ ≤ mean η := by
    calc
      δ = ∑ i, η.1 i * δ := by rw [← sum_mul, hη.total, one_mul]
      _ ≤ _ := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hη.rate i) (hδ.le.trans (hη.weight i))
  have hu (k : ℕ) : sizeMass η k * Real.exp (t * k) ≤
      k * (R^k / k.factorial * Real.exp (t * k)) / δ := by
    rw [sizeMass, div_mul_eq_mul_div, mul_assoc]
    have hp := (mass_pos hδ hη k).le
    exact (div_le_div_of_nonneg_left (by positivity) hδ hm).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mass_bound hδ hη k) (Real.exp_pos _).le)
        (by positivity)) hδ.le)
  have hs' := (weighted_series_first R t).div_const δ
  have hs := Summable.of_nonneg_of_le
    (fun k => mul_nonneg (sizeMass_nonneg hδ hη k) (Real.exp_pos _).le) hu hs'.summable
  exact ⟨hs, hasSum_le hu hs.hasSum hs'⟩

theorem cutoff_exp (hn : 0 < n) {k : ℕ} (hk : degreeCutoff n < k) (M : ℕ) :
    (n : ℝ)^M ≤ Real.exp (M * (k : ℝ)) := by
  have hk' := (Nat.floor_lt (Real.log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast hn))).mp hk
  rw [← Real.exp_log (show 0 < (n : ℝ) by positivity), ← Real.exp_natCast_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hk'.le (Nat.cast_nonneg M))

/-- Uniform bound for a weighted tail, including the absolute contributions
of arbitrary bounded functions of degree. -/
theorem weighted_tail {w F : ℕ → ℝ} {B C : ℝ} (hn : 0 < n) (M : ℕ)
    (hB : 0 ≤ B) (hF : ∀ k, |F k| ≤ B) (hw : ∀ k, 0 ≤ w k)
    (hm : Summable (fun k => w k * Real.exp (M * (k : ℝ))) ∧
      (∑' k, w k * Real.exp (M * (k : ℝ))) ≤ C) :
    Summable (fun k => if degreeCutoff n < k then w k * F k else 0) ∧
      |∑' k, if degreeCutoff n < k then w k * F k else 0| ≤ B * C / (n : ℝ)^M := by
  have hu (k : ℕ) : |if degreeCutoff n < k then w k * F k else 0| ≤
      B * (w k * Real.exp (M * (k : ℝ))) / (n : ℝ)^M := by
    have h := hw k
    split
    · rename_i hk
      rw [abs_mul, abs_of_nonneg h, le_div_iff₀ (by positivity)]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (hF k) h) (cutoff_exp hn hk M)
        (by positivity) (by positivity)).trans_eq (by ring)
    · rw [abs_zero]
      positivity
  have hs := (hm.1.hasSum.mul_left B).div_const ((n : ℝ)^M)
  have ha := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hu hs.summable
  have hs' := (summable_abs_iff.mp ha).hasSum
  have hl := (hasSum_le hu ha.hasSum hs).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.2 hB) (by positivity))
  refine ⟨hs'.summable, abs_le.mpr ⟨neg_le.mp ?_, ?_⟩⟩
  · exact (hasSum_le (fun k => neg_le_abs _) hs'.neg ha.hasSum).trans hl
  · exact (hasSum_le (fun k => le_abs_self _) hs' ha.hasSum).trans hl

private theorem probability_tail {w : ℕ → ℝ} {C : ℝ} (hn : 0 < n) (M : ℕ)
    (hw : ∀ k, 0 ≤ w k)
    (hm : Summable (fun k => w k * Real.exp (M * (k : ℝ))) ∧
      (∑' k, w k * Real.exp (M * (k : ℝ))) ≤ C) :
    (∑' k, if degreeCutoff n < k then w k else 0) ≤ C / (n : ℝ)^M := by
  simpa only [mul_one, one_mul] using le_of_abs_le
    (weighted_tail hn M zero_le_one (F := fun _ => 1) (fun _ => le_of_eq abs_one) hw hm).2

theorem mass_tail [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n) (M : ℕ) :
    (∑' k, if degreeCutoff n < k then mass η k else 0) ≤
      Real.exp (R * Real.exp M) / (n : ℝ)^M :=
  probability_tail hn M (fun k => (mass_pos hδ hη k).le) (mass_exp hδ hη _)

theorem sizeMass_tail [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n) (M : ℕ) :
    (∑' k, if degreeCutoff n < k then sizeMass η k else 0) ≤
      (Real.exp (R * Real.exp M) * (R * Real.exp M) / δ) / (n : ℝ)^M :=
  probability_tail hn M (sizeMass_nonneg hδ hη) (sizeMass_exp hδ hη _)

/-- A union bound over all graph vertices. The extra exponent absorbs
the number of vertices without any independence assumption on their degrees. -/
theorem graph_degree_tail (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 0 < n) (hv : 2 * R^2 / δ ≤ (n : ℝ)) (hR : R ≤ (n : ℝ)) (M : ℕ) :
    graphAvg (n := n) η τ degreeFailure ≤ Real.exp (R * Real.exp ((M+1 : ℕ) : ℝ)) / (n : ℝ)^M := by
  let t : ℝ := (M+1 : ℕ)
  let F (i : Fin n) (g : Graph n) := Real.exp (t * degree g i)
  have hpt (g : Graph n) : degreeFailure g * (n : ℝ)^(M+1) ≤ ∑ i, F i g := by
    unfold degreeFailure
    split
    · rename_i hex
      obtain ⟨i, hi⟩ := hex
      rw [one_mul]
      exact (cutoff_exp hn hi (M+1)).trans (single_le_sum
        (f := fun j => F j g) (fun _ _ => (Real.exp_pos _).le) (mem_univ i))
    · rw [zero_mul]
      exact sum_nonneg fun _ _ => (Real.exp_pos _).le
  have hu := graph_mono hδ hη ht hv hpt
  rw [graph_sum η τ F] at hu
  have hh : graphAvg (n := n) η τ degreeFailure * (n : ℝ)^(M+1) ≤
      (n : ℝ) * Real.exp (R * Real.exp t) := by
    have he := hu.trans (sum_le_sum fun i _ => degree_exp hδ hη τ hR i t)
    simpa only [graphAvg, edgeAvg, ← mul_assoc, ← sum_mul,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using he
  rw [le_div_iff₀ (by positivity)]
  rw [pow_succ, ← mul_assoc, mul_comm _ (Real.exp _)] at hh
  exact le_of_mul_le_mul_right hh (by positivity)

/-- The comparison law in Step 4 has the same bound for every graph event. -/
theorem Expect_swapped_graph [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ)
    (F : Graph n → ℝ) :
    Expect (swappedMass η τ) (fun _ g _ => F g) = graphAvg η τ F := by
  change _ = jointAvg η τ (fun _ g => F g)
  rw [← Expect_joint hδ hη]
  unfold Expect
  rw [sum_comm, sum_comm (s := (univ : Finset (Fin n → Label ℓ)))]
  simp only [← sum_mul, swappedMass_graph]

private theorem absorb_constant (hn : 0 < n) (M : ℕ) {C : ℝ} (hc : C ≤ (n : ℝ)) :
    C / (n : ℝ)^(M+1) ≤ 1 / (n : ℝ)^M := by
  refine (div_le_div_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- One deterministic degree cutoff works simultaneously for the whole box
of parameters. Each error is smaller than any prescribed inverse power. -/
theorem degree_truncation (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : Param ℓ, InBox δ R η → ∀ τ : ℝ, |τ| ≤ 1 →
      graphAvg (n := n) η τ degreeFailure ≤ 1 / (n : ℝ)^M ∧
      (∑' k, if degreeCutoff n < k then mass η k else 0) ≤ 1 / (n : ℝ)^M ∧
      (∑' k, if degreeCutoff n < k then sizeMass η k else 0) ≤ 1 / (n : ℝ)^M := by
  have he := tendsto_natCast_atTop_atTop (R := ℝ)
  let t : ℝ := (M+1 : ℕ)
  filter_upwards [eventually_gt_atTop 0, he.eventually (eventually_ge_atTop R),
    he.eventually (eventually_ge_atTop (2*R^2/δ)),
    he.eventually (eventually_ge_atTop (Real.exp (R * Real.exp ((M+1+1 : ℕ) : ℝ)))),
    he.eventually (eventually_ge_atTop (Real.exp (R * Real.exp t))),
    he.eventually (eventually_ge_atTop (Real.exp (R * Real.exp t) * (R * Real.exp t) / δ))]
    with n hn hR hv hg hp hs
  intro η hη τ ht
  exact ⟨(graph_degree_tail hδ hη ht hn hv hR (M+1)).trans (absorb_constant hn M hg),
    (mass_tail hδ hη hn (M+1)).trans (absorb_constant hn M hp),
    (sizeMass_tail hδ hη hn (M+1)).trans (absorb_constant hn M hs)⟩

/-- On the good graph event every degree function is given by its finite
expansion in degree indicators. This identity holds for all choices of the
function after the graph has been sampled. -/
theorem degree_indicator_sum {g : Graph n} (hg : degreeFailure g = 0)
    (F : ℕ → ℝ) (i : Fin n) :
    (∑ k ∈ range (degreeCutoff n + 1), F k * (if degree g i = k then 1 else 0)) =
      F (degree g i) := by
  have hi : degree g i ≤ degreeCutoff n := by
    by_contra! h
    simp [degreeFailure, show ∃ j, degreeCutoff n < degree g j from ⟨i, h⟩] at hg
  simp [mul_ite, Nat.lt_succ_of_le hi]

/-- The corresponding deterministic expansion of a population mean incurs
only the weighted tail error. -/
theorem weighted_truncation {w F : ℕ → ℝ} {B C : ℝ} (hn : 0 < n) (M : ℕ)
    (hB : 0 ≤ B) (hF : ∀ k, |F k| ≤ B) (hw : ∀ k, 0 ≤ w k)
    (hm : Summable (fun k => w k * Real.exp (M * (k : ℝ))) ∧
      (∑' k, w k * Real.exp (M * (k : ℝ))) ≤ C) :
    Summable (fun k => w k * F k) ∧
      |(∑' k, w k * F k) - ∑ k ∈ range (degreeCutoff n + 1), w k * F k| ≤
        B * C / (n : ℝ)^M := by
  obtain ⟨hs, hu⟩ := weighted_tail hn M hB hF hw hm
  have hf : HasSum (fun k => if degreeCutoff n < k then 0 else w k * F k)
      (∑ k ∈ range (degreeCutoff n + 1), w k * F k) := by
    have hh := hasSum_sum (s := range (degreeCutoff n + 1)) fun i _ =>
      hasSum_ite_eq' i (w i * F i)
    refine hh.congr_fun fun k => ?_
    by_cases h : degreeCutoff n < k
    · simp [h, not_le.mpr h]
    · simp [h, le_of_not_gt h]
  have ha := hs.hasSum.add hf
  have ht : HasSum (fun k => w k * F k) _ := ha.congr_fun (by intro k; by_cases h : degreeCutoff n < k <;> simp [h])
  rw [ht.tsum_eq, add_sub_cancel_right]
  exact ⟨ht.summable, hu⟩

/-- Simultaneous form of Steps 4 and 5, with a real failure exponent. Both
experiments have the same exceptional graph probability. The functions
inside the population means can vary with n and with the model parameters. -/
theorem degree_truncation_rpow (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R B M : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ η : Param ℓ, InBox δ R η → ∀ τ : ℝ, |τ| ≤ 1 →
      graphAvg (n := n) η τ degreeFailure ≤ (n : ℝ)^(-M) ∧
      Expect (swappedMass η τ) (fun _ (g : Graph n) _ => degreeFailure g) ≤ (n : ℝ)^(-M) ∧
      ∀ F : ℕ → ℝ, (∀ k, |F k| ≤ B) →
        |(∑' k, mass η k * F k) - ∑ k ∈ range (degreeCutoff n + 1), mass η k * F k| ≤
          (n : ℝ)^(-M) ∧
        |(∑' k, sizeMass η k * F k) - ∑ k ∈ range (degreeCutoff n + 1), sizeMass η k * F k| ≤
          (n : ℝ)^(-M) := by
  let L := ⌈M⌉₊
  let t : ℝ := (L+1 : ℕ)
  have he := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [degree_truncation ℓ hδ R L, eventually_gt_atTop 0,
    he.eventually (eventually_ge_atTop (B * Real.exp (R * Real.exp t))),
    he.eventually (eventually_ge_atTop (B * (Real.exp (R * Real.exp t) * (R * Real.exp t) / δ)))]
    with n hg hn hp hs
  intro η hη τ ht
  have hr : 1 / (n : ℝ)^L ≤ (n : ℝ)^(-M) := by
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg (Nat.le_ceil M))
  have h := (hg η hη τ ht).1.trans hr
  rw [Expect_swapped_graph hδ hη]
  refine ⟨h, h, fun F hF => ?_⟩
  have hB := (abs_nonneg _).trans (hF 0)
  exact ⟨(weighted_truncation hn (L+1) hB hF (fun k => (mass_pos hδ hη k).le)
    (mass_exp hδ hη _)).2.trans ((absorb_constant hn L hp).trans hr),
    (weighted_truncation hn (L+1) hB hF (sizeMass_nonneg hδ hη)
    (sizeMass_exp hδ hη _)).2.trans ((absorb_constant hn L hs).trans hr)⟩

end GraphClustering.Path
end
