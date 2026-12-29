module

public import GraphInputsMixed

/-! Conditional means, mixed traces and diagram inputs for Lemma 7.
The constants are chosen before the sample size, level, direction,
graph, population and list. All search orders use the same pair of
candidate and oracle matrices in each study. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GraphInputs

open Degree LocalLaw PairTest CandidateNet Inference Real Matrix
open scoped RealInnerProductSpace Classical

variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {δ R τ B B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}

omit [NeZero ℓ] in
theorem x_bound (hn : 0 < n) (hb : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) :
    √(X v ⬝ᵥ X v) ≤ 2 := by
  have hv (i : Fin n) : X v i * X v i = v.2 i / n := by
    have ht := div_nonneg (hb i).1 (Nat.cast_nonneg n)
    simp only [X,Path.vertexSignal,Path.signal]
    split <;> simp only [one_mul,neg_mul,mul_neg,neg_neg,Real.mul_self_sqrt ht]
  have hu : X v ⬝ᵥ X v ≤ 2 := by
    simp only [dotProduct,hv,← sum_div]
    rw [div_le_iff₀ (by positivity)]
    exact (sum_le_sum (s := univ) (fun i _ => (hb i).2)).trans_eq (by simp [mul_comm])
  exact sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩

theorem u_bound (hn : 0 < n) (hw : |w ⬝ᵥ w / p - 1| ≤ Path.scale n) :
    √(direction w ⬝ᵥ direction w) ≤ 2 := by
  rw [direction_dot]
  exact sqrt_le_iff.mpr ⟨by norm_num,by linarith [(abs_le.mp hw).2,Replicate.scale_upper hn]⟩

structure Budget (F : Classes ℓ) (D c A b K : ℝ) : Prop where
  large : 2 ≤ K
  aspect : b ≤ K
  strength : √2 / exp (-(F.R+1)) ≤ K
  moments : Path.momentCap D (lower F) ≤ K
  error : discrepancy F D c ≤ K
  total : A + discrepancy F D c ≤ K

omit [NeZero ℓ] in
theorem exists_budget (F : Classes ℓ) (D c A b : ℝ) : ∃ K, Budget F D c A b K := by
  let K := max (max 2 b) (max (max (√2 / exp (-(F.R+1))) (Path.momentCap D (lower F)))
    (max (discrepancy F D c) (A + discrepancy F D c)))
  have h₁ : 2 ≤ K ∧ b ≤ K := max_le_iff.mp (le_max_left _ _)
  have h₂ : (√2 / exp (-(F.R+1)) ≤ K ∧ Path.momentCap D (lower F) ≤ K) ∧
      (discrepancy F D c ≤ K ∧ A + discrepancy F D c ≤ K) := by
    unfold K
    exact ⟨max_le_iff.mp (le_trans (le_max_left _ _) (le_max_right _ _)),
      max_le_iff.mp (le_trans (le_max_right _ _) (le_max_right _ _))⟩
  exact ⟨K,h₁.1,h₁.2,h₂.1.1,h₂.1.2,h₂.2.1,h₂.2.2⟩

private theorem level_bound {x u E : ℝ} (hn : 0 < n) (hlog : 1 ≤ log n) (hA : 0 ≤ A)
    (hh : max (l-1) 0 ≤ A * Replicate.rho n)
    (hu : |u| ≤ 1) (hx : |x - √l * u| ≤ E * Path.scale n) (ht : A + E ≤ K) :
    |x| ≤ 1 + K * log n * Path.scale n := by
  have hp := (Replicate.scale_pos hn).le
  have hs : √l ≤ 1 + max (l-1) 0 := by
    have h0 : 0 ≤ max (l-1) 0 := le_max_right _ _
    have h1 : l-1 ≤ max (l-1) 0 := le_max_left _ _
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
  have h₁ : |√l * u| ≤ 1 + A * (log n * Path.scale n) := by
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact (mul_le_of_le_one_right (sqrt_nonneg _) hu).trans
      (hs.trans (by gcongr; exact hh.trans (mul_le_mul_of_nonneg_left (Replicate.rho_le hlog) hA)))
  have h₂ : |x - √l * u| ≤ log n * (E * Path.scale n) :=
    hx.trans (le_mul_of_one_le_left ((abs_nonneg _).trans hx) hlog)
  have h₃ := mul_le_mul_of_nonneg_right ht (mul_nonneg (zero_le_one.trans hlog) hp)
  linarith only [h₁,h₂,h₃,abs_sub_abs_le_abs_sub x (√l*u)]

theorem Linked.control (h : Linked F B₁ B₂ P ξ v) (hv : v ∈ Good F B₁ B₂ D c C P)
    (hK : Budget F D c A b K) (hA : 0 ≤ A) (hs : Probe.Side n p b) (hlog : 1 ≤ log n)
    (hP : P ∈ F.atLevel l) (hl : l ≤ 2) (hh : max (l-1) 0 ≤ A * Replicate.rho n)
    (hb : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) (hw : |w ⬝ᵥ w / p - 1| ≤ Path.scale n) :
    Control F B₁ B₂ P ξ v w l K := by
  have hn := hs.hn
  have hp := (Replicate.scale_pos hn).le
  have hlarge : 1 ≤ K := (by norm_num : (1:ℝ) ≤ 2).trans hK.large
  have ha : Cycle.Diag.Aspect (Fin n) (Fin p) b := by
    constructor
    · simpa only [Fintype.card_fin] using hs.aspect
    · simpa only [Fintype.card_fin] using hs.reverse
  have hp' := original F hP
  have hν := (Path.Basis.generating_calibration P (half_pos F.positive) hp'.box
    F.strong_lt hp'.strong F.limit_lt hp'.level (hP.2.2.trans_le hl)).2.2.1
  have hm := h.bounds hv
  refine ⟨hlarge,ha.mono hK.aspect,fun e η he => hm.positive ⟨(e,η),he⟩,
    fun e η he => hm.symm ⟨(e,η),he⟩,fun e η he => hm.trace ⟨(e,η),he⟩,
    ?_, ?_, ?_, ?_, hν.trans hK.strength, (x_bound hn hb).trans hK.large,
    (u_bound hn hw).trans hK.large, ?_⟩
  · intro e η he
    exact (h.moments hv hn he).1.trans
      (mul_le_mul_of_nonneg_right hK.moments (Nat.cast_nonneg _))
  · intro e η he
    exact (h.signal hv hn hP.2.2 hl hw he).trans (mul_le_mul_of_nonneg_right hK.error hp)
  · intro e η f θ he hf
    exact (h.mixed hv hn he hf).trans (mul_le_mul_of_nonneg_right hK.error hp)
  · intro e η he
    have hu : |affinity P η e| ≤ 1 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [h.unit _ _ he,h.unit _ _ (.inl ⟨rfl,rfl⟩),one_mul]
    exact level_bound hn hlog hA hh hu (h.signal hv hn hP.2.2 hl hw he) hK.total
  · intro e η he
    exact (h.moments hv hn he).2.trans (hK.moments.trans
      (le_mul_of_one_le_right (zero_le_one.trans hlarge) hlog))

/-- The error bound and the diagram constant hold simultaneously for
all scales. T controls the common fit, C controls the local fit. -/
theorem control_eventually (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (C T D c A b : ℝ) (hA : 0 ≤ A) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ n : ℕ in atTop, ∀ p : ℕ, Probe.Side n p b →
    ∀ (P : Population ℓ) (l : ℝ), P ∈ F.atLevel l → l ≤ 2 →
      max (l-1) 0 ≤ A * Replicate.rho n →
    ∀ ξ : Param ℓ, InBox (F.δ/2) (F.R+1) ξ → dist ξ P.η ≤ T * noise n →
    ∀ (v : Vertex n ℓ) (w : Fin p → ℝ), v ∈ Good F B₁ B₂ D c C P →
      (∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) → |w ⬝ᵥ w / p - 1| ≤ Path.scale n →
      Control F B₁ B₂ P ξ v w l K := by
  obtain ⟨K,hK⟩ := exists_budget F D c A b
  refine ⟨K,(by norm_num : (1:ℝ) ≤ 2).trans hK.large,?_⟩
  filter_upwards [linked_eventually S hB hB' C T,
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop |>.eventually (eventually_ge_atTop 1)]
    with n hn hlog
  intro p hs P l hP hl hh ξ hξ hd v w hv hb hw
  exact (hn P l hP ξ hξ hd v D c hv).control hv hK hA hs hlog hP hl hh hb hw

end GraphClustering.GraphInputs
end
