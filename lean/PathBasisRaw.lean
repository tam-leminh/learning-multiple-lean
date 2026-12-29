module

public import PathBasisUniform

/-! Apply the five simultaneous comparisons to the actual raw bounds.
The population estimates concern only the means of fixed truncated tuples. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Basis

open MeasureTheory Real Filter Degree PairTest
open scoped RealInnerProductSpace

variable {n ℓ L : ℕ} {ι : Type*} {η : Param ℓ} {ν : Fin ℓ → Measure ℝ}
  {τ B t₀ C c δ R M : ℝ} {s : Candidate} {e : ι → Candidate}

def center (n : ℕ) (η : Param ℓ) (τ : ℝ) (ν : Fin ℓ → Measure ℝ)
    (L : ℕ) (opened : Bool) {j : ℕ} (u : Fin j → Candidate) : ℝ :=
  ∫ y, statistic opened η L (fun i => truncate (degreeCutoff n) (u i)) y ∂comparison n η τ ν

structure MeanBounds (n : ℕ) (η : Param ℓ) (τ : ℝ) (ν : Fin ℓ → Measure ℝ)
    (L : ℕ) (s : Candidate) (e : ι → Candidate) (C c : ℝ) : Prop where
  first : ∀ i, |center n η τ ν L true (fun _ : Fin 1 => e i) -
    ⟪vector η s, vector η (e i)⟫| ≤ c * scale n
  mixed : ∀ i k, |center n η τ ν L false ![e i,e k] -
    ⟪vector η (e i), vector η (e k)⟫| ≤ c * scale n
  second : ∀ i, center n η τ ν L true (fun _ : Fin 2 => e i) ≤ C
  fourth : ∀ i, center n η τ ν L true (fun _ : Fin 4 => e i) ≤ C
  trace4 : ∀ i, center n η τ ν L false (fun _ : Fin 4 => e i) ≤ C

theorem rawEvent_of_five (hn : 0 < n) (hC : 0 ≤ C)
    (he : ∀ i, Bounded t₀ B (e i)) (hm : MeanBounds n η τ ν L s e C c)
    (v : Vertex n ℓ) (h : ∀ z ∈ orders, ∀ u : Fin z.2 → Candidate,
      (∀ i, Bounded t₀ B (u i)) →
      |statistic z.1 η L u v - center n η τ ν L z.1 u| ≤ scale n) :
    rawEvent η L s e (C+1) (1+c) v := by
  have hh (o : Bool) (j : ℕ) (hj : (o,j) ∈ orders) (i : ι) :=
    h (o,j) hj (fun _ => e i) (fun _ => he i)
  have hs : scale n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by norm_num)
  have hbound (x y : ℝ) (hxy : |x-y| ≤ scale n) (hy : y ≤ C) : x ≤ C+1 :=
    by linarith only [hs,hy,(abs_le.mp hxy).2]
  have hsq : C+1 ≤ (C+1)^2 := by nlinarith
  have htri (x y z : ℝ) (hxy : |x-y| ≤ scale n) (hyz : |y-z| ≤ c * scale n) :
      |x-z| ≤ (1+c) * scale n := by
    exact (abs_sub_le x y z).trans ((add_le_add hxy hyz).trans_eq (by ring))
  constructor
  · intro i
    exact raw_symm _ _ _
  · intro i
    have hi := hh true 1 (by decide) i
    rw [statistic_open, pow_one] at hi
    exact htri _ _ _ hi (hm.first i)
  · intro i k
    have hi := h (false,2) (by decide) ![e i,e k] (by
      intro m
      fin_cases m <;> simp [he])
    rw [statistic_mixed] at hi
    exact htri _ _ _ hi (hm.mixed i k)
  · intro i
    have hi := hh true 2 (by decide) i
    rw [statistic_open] at hi
    exact (hbound _ _ hi (hm.second i)).trans hsq
  · intro i
    have hi := hh true 4 (by decide) i
    rw [statistic_open] at hi
    exact (hbound _ _ hi (hm.fourth i)).trans hsq
  · intro i
    have hi := hh false 4 (by decide) i
    rw [statistic_trace] at hi
    exact hbound _ _ hi (hm.trace4 i)

/-- Fixed-parameter input for the raw event of (46). This isolates the
remaining checks on the comparison sampler, the individual deletion
moments and the five deterministic comparisons of means. -/
theorem uniform_raw [NeZero ℓ] (hδ : 0 < δ) (hR : δ ≤ R) (hM : 0 < M) :
    ∃ b : ℕ, 0 < b ∧ ∀ A B K : ℝ, 0 ≤ A → 0 ≤ K →
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ) (τ : ℝ), InBox δ R η → |τ| ≤ 1 →
      ∀ (ν : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)]
        (L : ℕ) (t₀ : ℝ), (L:ℝ)+1 ≤ K * (1+log n) → 0 < t₀ →
      ∀ (E : Fin n → Type*) [∀ i, MeasurableSpace (E i)] (μ : ∀ i, Measure (E i))
        [∀ i, IsProbabilityMeasure (μ i)] (q : (∀ i, E i) → Vertex n ℓ),
      MeasurePreserving q (Measure.pi μ) (comparison n η τ ν) →
      (∀ z ∈ orders, BasisDeletion μ
        (fun r : Word z.2 (degreeCutoff n) L => element z.1 η t₀ r ∘ q) b A) →
      ∀ (s : Candidate) (e : ι → Candidate) (C c : ℝ), 0 ≤ C →
      (∀ i, Bounded t₀ B (e i)) → MeanBounds n η τ ν L s e C c →
      (vertexLaw n η τ ν).real {v | ¬rawEvent η L s e (C+1) (1+c) v} ≤ 95 * (n:ℝ)^(-M) := by
  obtain ⟨b,hb,hu⟩ := uniform_five (ℓ := ℓ) hδ hR hM
  refine ⟨b,hb,?_⟩
  intro A B K hA hK
  filter_upwards [hu A B K hA hK, eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ))]
    with n h hn hc
  intro η τ hη ht ν _ L t₀ hL ht₀ E _ μ _ q hq hdel s e C c hC he hm
  have : IsProbabilityMeasure (vertexLaw n η τ ν) := vertexLaw_prob hδ hη ht hc
  obtain ⟨bad,_,hbad,hgood⟩ := h η τ hη ht ν L t₀ hL ht₀ E μ q hq hdel
  refine (measureReal_mono ?_).trans hbad
  intro v hv
  exact by_contra fun hx => hv (rawEvent_of_five hn hC he hm v (hgood v hx))

/-- The manuscript's minimal path cutoff meets the logarithmic
hypothesis in uniform_raw, with K depending only on B₂. -/
theorem cutoff_growth {B₂ : ℝ} (hB : 0 < B₂) (hB' : B₂ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n L : ℕ), 0 < n →
      (1 < L → 1 < (n:ℝ) * B₂^(3*(L-1))) →
      (L:ℝ)+1 ≤ K * (1+log n) := by
  have hb : 0 < -3 * log B₂ := mul_pos_of_neg_of_neg (by norm_num) (log_neg hB hB')
  refine ⟨2 + 1 / (-3 * log B₂), by positivity, ?_⟩
  intro n L hn hx
  have hl : 0 ≤ log n := log_nonneg (by exact_mod_cast hn)
  have he : (L:ℝ)-1 ≤ log n / (-3 * log B₂) := by
    by_cases h : 1 < L
    · have ht := log_pos (hx h)
      rw [log_mul (by positivity) (by positivity), log_pow, Nat.cast_mul,
        Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one, Nat.cast_ofNat] at ht
      rw [le_div_iff₀ hb]
      linarith only [ht]
    · exact (sub_nonpos.mpr (by exact_mod_cast le_of_not_gt h)).trans (div_nonneg hl hb.le)
  rw [mul_add, mul_one, add_mul, div_mul_eq_mul_div, one_mul]
  linarith only [hl,he,div_pos zero_lt_one hb]

/-- Translating the two graph interaction constraints into the common
window used in the factorization. -/
theorem bounded_of_subcritical {u : Candidate} {cg B₂ : ℝ} (hcg : 0 < cg)
    (hg : ∀ i, |u.g i| ≤ B) (hh : ∀ i, |u.h i| ≤ B)
    (ht : |u.t| ≤ 1) (hsub : cg * u.t^2 ≤ B₂) :
    Bounded (min 1 (Real.sqrt (B₂/cg))) B u := by
  refine ⟨hg,hh,le_min ht (Real.le_sqrt_of_sq_le ?_)⟩
  rw [sq_abs, le_div_iff₀ hcg, mul_comm]
  exact hsub

end GraphClustering.Path.Basis
end
