module

public import TrialGraphMatrix

/-! Deterministic stability of the normalization and moment bounds in (38).
The same color draws work for every bounded pair of endpoint functions. -/

@[expose] public section
noncomputable section
open Finset Matrix Real Filter
open scoped Classical Matrix.Norms.Frobenius
namespace GraphClustering.Path.Approx

variable {n L R : ℕ} {A B : Mat n} {δ d G K ε : ℝ}

/-- The two endpoint factors contribute at most G² to the Frobenius error. -/
theorem bounded_raw_error {D : Data n} {C : Color.Draws n L R} {e : Candidate}
    (hG : 0 < G) (h : Accurate D C) (he : Basis.Bounded 1 G e) :
    ‖raw D C e - Path.raw D L e‖ ≤ G^2 * ((n:ℝ)^4)⁻¹ := by
  let f (v w : Fin n) := Color.approximate D C e.t v w - paths D L e.t v w
  have hh (v w : Fin n) :
      |(raw D C e - Path.raw D L e) v w| ≤ G^2 * |f v w| := by
    have heq : (raw D C e - Path.raw D L e) v w =
        e.h (degree D v) * e.h (degree D w) * f v w := by
      simp only [Matrix.sub_apply,raw,of_apply,raw_entry,f]
      ring
    rw [heq,abs_mul,abs_mul,sq]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (he.h _) (he.h _) (abs_nonneg _) hG.le) (abs_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h _ he.t) (sq_nonneg G))
  rw [norm_eq,Color.pathError,← sqrt_sq (sq_nonneg G),← sqrt_mul (sq_nonneg _),
    Color.sqNorm,mul_sum]
  refine sqrt_le_sqrt (sum_le_sum fun v _ => ?_)
  rw [mul_sum]
  refine sum_le_sum fun w _ => ?_
  simpa only [mul_pow,sq_abs,f] using pow_le_pow_left₀ (abs_nonneg _) (hh v w) 2

theorem normalization_difference (hn : 1 ≤ (n:ℝ)) (hA : A.IsSymm) (hB : B.IsSymm)
    (he : ‖B - A‖ ≤ ε) (hu : ε ≤ 1) (hk : √(Z A) ≤ K) :
    |Z B - Z A| ≤ (2*K+1)*ε := by
  have hh := (abs_norm_sub_norm_le B A).trans he
  rw [norm_factor hn hB,norm_factor hn hA,← sub_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hh
  have ht := (le_mul_of_one_le_right (abs_nonneg _) (one_le_sqrt.mpr hn)).trans hh
  have hsum : √(Z B) + √(Z A) ≤ 2*K+1 := by linarith only [hk,hu,(abs_le.mp ht).2]
  have heq : Z B - Z A = (√(Z B)+√(Z A))*(√(Z B)-√(Z A)) := by
    rw [← sq_sub_sq,Real.sq_sqrt (Z_nonneg hB),Real.sq_sqrt (Z_nonneg hA)]
  rw [heq,abs_mul,abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))]
  exact mul_le_mul hsum ht (abs_nonneg _)
    ((add_nonneg (sqrt_nonneg _) (sqrt_nonneg _)).trans hsum)

/-- The probability statement only needs the common event Accurate.
The constants d, G and K are fixed before the data and the candidate. -/
theorem stable (hd : 0 < d) (hG : 0 < G) (hK : 2 ≤ K) :
    ∀ᶠ n : ℕ in atTop, ∀ {L R : ℕ} {D : Data n} {C : Color.Draws n L R} {e : Candidate},
      Accurate D C → Basis.Bounded 1 G e →
      d ≤ √(Z (Path.raw D L e)) → √(Z (Path.raw D L e)) ≤ K →
      let A := Path.raw D L e
      let B := raw D C e
      0 < Z B ∧ |Z B - Z A| ≤ scale n ∧
        Near (normalized A) (normalized B) (tolerance n (d/(G^2+1))) := by
  have hK' : 0 < K := by linarith
  have h₁ : 0 < min d 1/(G^2+1) := by positivity
  have h₂ : 0 < 1/((2*K+1)*G^2) := by positivity
  filter_upwards [small_eventually h₁ K,small_eventually h₂ K] with n hs ht
  intro L R D C e hc he hz hk
  let u := ((n:ℝ)^4)⁻¹
  have hu : 0 ≤ u := by unfold u; positivity
  have hs' : G^2*u < min d 1 := by
    have ha := (lt_div_iff₀ (by positivity : 0 < G^2+1)).mp hs.raw
    change 16*u*(G^2+1) < min d 1 at ha
    linarith only [ha,hu,mul_nonneg (sq_nonneg G) hu]
  have hadd : (2*K+1)*(G^2*u) ≤ scale n := by
    refine le_trans ?_ ht.mixed
    unfold tolerance
    rw [one_div,div_inv_eq_mul]
    change (2*K+1)*(G^2*u) ≤ 2*(32*u*((2*K+1)*G^2))
    linarith only [show 0 ≤ (2*K+1)*G^2*u by positivity]
  have ha := Path.raw_symm D L e
  have hb := raw_symm D C e
  have hh := bounded_raw_error hG hc he
  obtain ⟨hp,hn⟩ := normalized_error hs.size ha hb hd hz hh (hs'.trans_le (min_le_left _ _))
  refine ⟨hp,(normalization_difference hs.size ha hb hh
    (hs'.le.trans (min_le_right _ _)) hk).trans hadd,normalized_symm ha,normalized_symm hb,
    normalized_norm ha (sqrt_pos.mp (hd.trans_le hz)),normalized_norm hb hp,hn.trans ?_⟩
  unfold tolerance
  rw [div_div_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  change 2*(G^2*u) ≤ 32*u*(G^2+1)
  linarith only [hu,mul_nonneg (sq_nonneg G) hu]

/-- The three moment terms each increase by at most one. -/
theorem moments_stable (h : Near A B (tolerance n δ)) (hs : Small n δ K)
    (x : Probe.E n) (hx : ‖x‖ ≤ 2) :
    length (B *ᵥ x.ofLp) + length (B^2 *ᵥ x.ofLp) + (B^4).trace / n ≤
      length (A *ᵥ x.ofLp) + length (A^2 *ᵥ x.ofLp) + (A^4).trace / n + 3 := by
  have hn := zero_lt_one.trans_le hs.size
  have hx' : length x.ofLp ≤ 2 := (Replicate.norm_dot x).trans_le hx
  have h₂ := TrialSearch.color_square hs.size h hx' hs.fourth
  have he := (norm_nonneg _).trans h.error
  have h₁ : length (B *ᵥ x.ofLp) - length (A *ᵥ x.ofLp) ≤ 1 := by
    refine (abs_le.mp (h.length_sub hx')).2.trans ?_
    apply le_of_mul_le_mul_left _ hn
    have hu : 0 ≤ 2*(n:ℝ)-1 := by linarith [hs.size]
    linarith only [hs.fourth,mul_nonneg (show 0 ≤ 2*(n:ℝ)*(2*n-1) by positivity) he]
  have h₄ : (B^4).trace / n - (A^4).trace / n ≤ 1 := by
    rw [← sub_div,div_le_iff₀ hn,one_mul]
    exact (abs_le.mp ((h.fourth hs.size).trans hs.fourth)).2
  linarith only [h₁,h₂,h₄]

end GraphClustering.Path.Approx
end
