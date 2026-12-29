module

public import ProfileDefs
public import Profile

/-! Conditional moments and the two degree sums used in Appendix O, equation (48). -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

variable {ℓ : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e e' : Triple ℓ}

/-- H₀, the contribution at a uniformly sampled vertex. -/
def vertexProduct (η : Param ℓ) (e e' : Triple ℓ) : ℝ :=
  ∑' k, mass η k * (avg η e.1 k * avg η e'.1 k)

/-- J₀, the contribution at an endpoint of a path. -/
def endpointProduct (η : Param ℓ) (e e' : Triple ℓ) : ℝ :=
  ∑' k, sizeMass η k * (avg η e.2.1 k * avg η e'.2.1 k)

variable [NeZero ℓ]

theorem avg_nonneg (hδ : 0 < δ) (hη : InBox δ R η) {v : Fin ℓ → ℝ}
    (hv : ∀ i, 0 ≤ v i) (k : ℕ) : 0 ≤ avg η v k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (posterior_pos hδ hη k i).le (hv i)

theorem avg_le (hδ : 0 < δ) (hη : InBox δ R η) {v : Fin ℓ → ℝ} {a : ℝ}
    (hv : ∀ i, v i ≤ a) (k : ℕ) : avg η v k ≤ a := by
  calc
    _ ≤ ∑ i, posterior η k i * a :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv i) (posterior_pos hδ hη k i).le
    _ = _ := by rw [← Finset.sum_mul, posterior_sum hδ hη, one_mul]

theorem mass_mul_avg (hδ : 0 < δ) (hη : InBox δ R η) (v : Fin ℓ → ℝ) (k : ℕ) :
    mass η k * avg η v k = ∑ i, (η.1 i * phi (η.2 i) k) * v i := by
  rw [avg, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← mul_assoc, posterior, mul_div_cancel₀ _ (mass_pos hδ hη k).ne']

/-- Conditional Jensen inequality for the posterior weights. -/
theorem avg_sq_le (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e)
    (k : ℕ) : avg η e.2.1 k ^ 2 ≤ avg η e.1 k := by
  let m := avg η e.2.1 k
  have h : (∑ i, (2 * m * (posterior η k i * e.2.1 i) - posterior η k i * m ^ 2))
      ≤ avg η e.1 k := by
    apply Finset.sum_le_sum
    intro i _
    have hi : 2 * m * e.2.1 i - m ^ 2 ≤ e.1 i := by
      linarith only [sq_nonneg (m - e.2.1 i), he.r_sq_le i]
    linarith only [mul_le_mul_of_nonneg_left hi (posterior_pos hδ hη k i).le]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    posterior_sum hδ hη, one_mul] at h
  change 2 * m * m - m ^ 2 ≤ _ at h
  change m ^ 2 ≤ _
  linarith only [h]

private theorem weighted_sum {p f : ℕ → ℝ} {C : ℝ} (hp : HasSum p 1)
    (hp₀ : ∀ k, 0 ≤ p k) (hf : ∀ k, 0 ≤ f k ∧ f k ≤ C) :
    HasSum (fun k => p k * f k) (∑' k, p k * f k) ∧
      0 ≤ ∑' k, p k * f k ∧ (∑' k, p k * f k) ≤ C := by
  have h := hp.mul_right C
  rw [one_mul] at h
  have h₀ (k : ℕ) : 0 ≤ p k * f k := mul_nonneg (hp₀ k) (hf k).1
  have h₁ (k : ℕ) : p k * f k ≤ p k * C := mul_le_mul_of_nonneg_left (hf k).2 (hp₀ k)
  have hs := (Summable.of_nonneg_of_le h₀ h₁ h.summable).hasSum
  exact ⟨hs, hs.nonneg h₀, hasSum_le h₁ hs h⟩

theorem vertexProduct_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    HasSum (fun k => mass η k * (avg η e.1 k * avg η e'.1 k)) (vertexProduct η e e') ∧
      0 ≤ vertexProduct η e e' ∧ vertexProduct η e e' ≤ 16 := by
  apply weighted_sum (mass_hasSum hη) (fun k => (mass_pos hδ hη k).le)
  intro k
  have hq' := avg_nonneg hδ hη he'.q_nonneg k
  refine ⟨mul_nonneg (avg_nonneg hδ hη he.q_nonneg k) hq', ?_⟩
  exact (mul_le_mul (avg_le hδ hη he.q_le k) (avg_le hδ hη he'.q_le k)
    hq' (by norm_num)).trans (by norm_num)

theorem endpointProduct_bounds (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    HasSum (fun k => sizeMass η k * (avg η e.2.1 k * avg η e'.2.1 k))
      (endpointProduct η e e') ∧
      0 ≤ endpointProduct η e e' ∧ endpointProduct η e e' ≤ 4 := by
  apply weighted_sum (sizeMass_hasSum hδ hη) (sizeMass_nonneg hδ hη)
  intro k
  have hr' := avg_nonneg hδ hη he'.r_nonneg k
  refine ⟨mul_nonneg (avg_nonneg hδ hη he.r_nonneg k) hr', ?_⟩
  exact (mul_le_mul (avg_le hδ hη he.r_le k) (avg_le hδ hη he'.r_le k)
    hr' (by norm_num)).trans (by norm_num)

private theorem degree_zero_lower (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) :
    Real.exp (-R) ≤ mass η 0 * avg η e.1 0 := by
  rw [mass_mul_avg hδ hη]
  calc
    _ = (∑ i, η.1 i * e.1 i) * Real.exp (-R) := by rw [he.total, one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_right_comm, phi, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (hη.rate_le i))) (hδ.trans_le (hη.weight i)).le)
        (he.q_nonneg i)

/-- The contribution at degree zero already gives a uniform lower bound on H₀. -/
theorem vertexProduct_lower (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    Real.exp (-R) ^ 2 ≤ vertexProduct η e e' := by
  have hp := (mass_pos hδ hη 0).le
  have hp₁ : mass η 0 ≤ 1 := by
    have h := (mass_hasSum hη).summable.le_tsum 0 (fun k _ => (mass_pos hδ hη k).le)
    rwa [(mass_hasSum hη).tsum_eq] at h
  have hq := (degree_zero_lower hδ hη he').trans
    (mul_le_of_le_one_left (avg_nonneg hδ hη he'.q_nonneg 0) hp₁)
  rw [sq]
  refine (mul_le_mul (degree_zero_lower hδ hη he) hq (Real.exp_pos _).le
    (mul_nonneg hp (avg_nonneg hδ hη he.q_nonneg 0))).trans ?_
  rw [mul_assoc]
  exact (vertexProduct_bounds hδ hη he he').1.summable.le_tsum 0 fun k _ =>
    mul_nonneg (mass_pos hδ hη k).le
      (mul_nonneg (avg_nonneg hδ hη he.q_nonneg k) (avg_nonneg hδ hη he'.q_nonneg k))

/-- Cauchy–Schwarz at the common Poisson mixture, before equation (48). -/
theorem endpointProduct_sq_le (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    mean η * endpointProduct η e e' ^ 2 ≤ (1 + cg η) * vertexProduct η e e' := by
  let J := endpointProduct η e e'
  let C := 1 + cg η
  have hC : 0 < C := add_pos zero_lt_one (cg_pos hδ hη)
  have hH := (vertexProduct_bounds hδ hη he he').1
  have hJ := (endpointProduct_bounds hδ hη he he').1
  have h₁ := (hJ.mul_left (mean η)).mul_left (2 * J * C)
  have h₂ := ((mass_second_hasSum hδ hη).mul_left (J ^ 2)).add (hH.mul_left (C ^ 2))
  suffices h : 2 * J * C * (mean η * J) ≤
      J ^ 2 * (mean η * C) + C ^ 2 * vertexProduct η e e' by
    change mean η * J ^ 2 ≤ C * _
    apply le_of_mul_le_mul_left _ hC
    linarith only [h]
  refine hasSum_le (fun k => ?_) h₁ h₂
  rw [sizeMass, ← mul_assoc (mean η), mul_div_cancel₀ _ (mean_pos hδ hη).ne']
  have hprod : (avg η e.2.1 k * avg η e'.2.1 k) ^ 2 ≤ avg η e.1 k * avg η e'.1 k := by
    rw [mul_pow]
    exact mul_le_mul (avg_sq_le hδ hη he k) (avg_sq_le hδ hη he' k)
      (sq_nonneg _) (avg_nonneg hδ hη he.q_nonneg k)
  have hsq := sq_nonneg (J * k - C * (avg η e.2.1 k * avg η e'.2.1 k))
  have hp := (mass_pos hδ hη k).le
  linarith only [mul_nonneg hp hsq, mul_le_mul_of_nonneg_left hprod
    (mul_nonneg hp (sq_nonneg C))]

end GraphClustering.Degree
end
