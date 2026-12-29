module

public import SpikeFlip

/-! A second-moment bound for off-diagonal entries under individual row reflections. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory
namespace GraphClustering.Spike

variable {n : ℕ} {Ω : Type} [MeasurableSpace Ω]

private theorem sign_witness (a b : Fin n × Fin n) (hd : a.1 ≠ a.2)
    (h : a ≠ b) (h' : a.swap ≠ b) :
    ∃ i, sgn i a.1 * sgn i a.2 * (sgn i b.1 * sgn i b.2) = -1 := by
  by_cases h₁ : a.1 = b.1 ∨ a.1 = b.2
  · by_cases h₂ : a.2 = b.1 ∨ a.2 = b.2
    · rcases h₁ with e | e <;> rcases h₂ with f | f
      · exact False.elim (hd (e.trans f.symm))
      · exact False.elim (h (Prod.ext e f))
      · exact False.elim (h' (Prod.ext f e))
      · exact False.elim (hd (e.trans f.symm))
    · exact ⟨a.2, by simp [sgn,hd.symm,(not_or.mp h₂).1,(not_or.mp h₂).2]⟩
  · exact ⟨a.1, by simp [sgn,hd,(not_or.mp h₁).1,(not_or.mp h₁).2]⟩

private theorem flip_cancel (μ : Measure Ω) (g : Ω → ℝ) (hg : Measurable g)
    (f : Ω → Ω) (hf : MeasurePreserving f μ μ) (he : ∀ ω, g (f ω) = -g ω) :
    (∫ ω, g ω ∂μ) = 0 := by
  have hh : (∫ ω, g (f ω) ∂μ) = ∫ ω, g ω ∂μ := by
    rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable, hf.map_eq]
  simp_rw [he] at hh
  rw [integral_neg] at hh
  linarith only [hh]

private theorem sign_second (μ : Measure Ω) [IsProbabilityMeasure μ]
    (z : Fin n × Fin n → Ω → ℝ) (w : Fin n × Fin n → ℝ)
    (hm : ∀ a, Measurable (z a)) (hw : ∀ a ω, |z a ω| ≤ w a)
    (hs : ∀ a, w a.swap = w a) (hd : ∀ a, a.1 = a.2 → ∀ ω, z a ω = 0)
    (f : Fin n → Ω → Ω) (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (he : ∀ i a ω, z a (f i ω) = sgn i a.1 * sgn i a.2 * z a ω) :
    Integrable (fun ω => (∑ a, z a ω)^2) μ ∧
    (∫ ω, (∑ a, z a ω)^2 ∂μ) ≤ 2 * ∑ a, w a ^ 2 := by
  have hp a b ω : |z a ω * z b ω| ≤ w a * w b := by
    rw [abs_mul]
    exact mul_le_mul (hw a ω) (hw b ω) (abs_nonneg _) ((abs_nonneg _).trans (hw a ω))
  have hi (a b) : Integrable (fun ω => z a ω * z b ω) μ :=
    Integrable.of_bound ((hm a).mul (hm b)).aestronglyMeasurable (w a*w b)
      (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hp a b ω)
  have hc (a b) : (∫ ω, z a ω * z b ω ∂μ) ≤
      (if a = b then w a ^ 2 else 0) + (if a.swap = b then w a ^ 2 else 0) := by
    have hb : (∫ ω, z a ω * z b ω ∂μ) ≤ w a * w b := by
      simpa only [integral_const, probReal_univ, one_smul] using
        integral_mono (hi a b) (integrable_const (w a*w b)) (fun ω =>
          (le_abs_self _).trans (hp a b ω))
    by_cases h : a = b
    · subst b
      rw [ite_eq_left rfl]
      exact (hb.trans_eq (sq _).symm).trans (le_add_of_nonneg_right (by split <;> positivity))
    rw [ite_eq_right h,zero_add]
    by_cases h' : a.swap = b
    · subst b
      rw [ite_eq_left rfl,sq]
      rwa [hs] at hb
    rw [ite_eq_right h']
    by_cases hg : a.1 = a.2
    · simp [hd a hg]
    obtain ⟨i,hneg⟩ := sign_witness a b hg h h'
    refine le_of_eq (flip_cancel μ _ ((hm a).mul (hm b)) _ (hf i) fun ω => ?_)
    rw [he, he, mul_mul_mul_comm, hneg, neg_one_mul]
  have hx (ω : Ω) : (∑ a, z a ω)^2 = ∑ a, ∑ b, z a ω * z b ω := by
    rw [sq, sum_mul_sum]
  simp_rw [hx]
  refine ⟨integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hi a b, ?_⟩
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hi a b),two_mul,
    ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [integral_finsetSum _ (fun b _ => hi a b)]
  exact (sum_le_sum (s := univ) (fun b _ => hc a b)).trans_eq (by
    rw [sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq])

/-- No independence of the entries is needed. A sign change at an index
appearing only once forces a mixed product to have expectation zero. -/
theorem sign_bound (μ : Measure Ω) [IsProbabilityMeasure μ] (R : Ω → Fin n → Fin n → ℝ)
    (x : Fin n → ℝ) (u : ℝ) (hu : 0 ≤ u) (hm : ∀ i j, Measurable (fun ω => R ω i j))
    (hr : ∀ ω i j, i ≠ j → |R ω i j| ≤ u)
    (f : Fin n → Ω → Ω) (hf : ∀ i, MeasurePreserving (f i) μ μ)
    (he : ∀ i ω j k, R (f i ω) j k = sgn i j * sgn i k * R ω j k) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | a < |∑ i, ∑ j, if i = j then 0 else x i * x j * R ω i j|} ≤
      2 * u^2 * (∑ i, (x i)^2)^2 / a^2 := by
  let z (b : Fin n × Fin n) (ω : Ω) :=
    if b.1 = b.2 then 0 else x b.1 * x b.2 * R ω b.1 b.2
  let w (b : Fin n × Fin n) := |x b.1 * x b.2| * u
  have hz (b) : Measurable (z b) := by
    by_cases hb : b.1 = b.2
    · simp only [z,ite_eq_left hb]
      exact measurable_const
    · simp only [z,ite_eq_right hb]
      exact measurable_const.mul (hm _ _)
  have hw (b) (ω) : |z b ω| ≤ w b := by
    by_cases hb : b.1 = b.2
    · unfold z
      rw [ite_eq_left hb,abs_zero]
      unfold w
      positivity
    unfold z
    rw [ite_eq_right hb,abs_mul]
    exact mul_le_mul_of_nonneg_left (hr ω _ _ hb) (abs_nonneg _)
  have hs (b) : w b.swap = w b := by simp [w,mul_comm]
  have hd (b : Fin n × Fin n) (h : b.1 = b.2) (ω) : z b ω = 0 := by simp only [z,ite_eq_left h]
  have hflip (i) (b) (ω) : z b (f i ω) = sgn i b.1 * sgn i b.2 * z b ω := by
    unfold z
    split
    · rw [mul_zero]
    · rw [he]
      ring
  obtain ⟨hi,hh⟩ := sign_second μ z w hz hw hs hd f hf hflip
  have hsum : (∑ b, w b ^ 2) = u^2 * (∑ i, (x i)^2)^2 := by
    rw [Fintype.sum_prod_type, sq (∑ i, (x i)^2), sum_mul_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold w
    rw [mul_pow,sq_abs,mul_pow,mul_comm]
  rw [hsum,← mul_assoc] at hh
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ => sq_nonneg _) hi (a^2)
  rw [le_div_iff₀ (by positivity),mul_comm]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (sq_nonneg _)).trans (hmark.trans hh)
  intro ω hω
  change a ^ 2 ≤ (∑ b, z b ω)^2
  rw [← sq_abs (∑ b, z b ω), Fintype.sum_prod_type]
  exact pow_le_pow_left₀ ha.le (le_of_lt hω) 2

end GraphClustering.Spike
end
