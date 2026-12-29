module

public import UniformTotalInitial

/-! The one-network search with the separation parameter as a scalar
input. The step bound uses only the cap on the dyadic scale. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
namespace GraphClustering.UniformTotal

open Inference LocalLaw TrialSearch UniformLayout UniformDesign
variable {ℓ n p N M : ℕ} {F : Classes ℓ} {Λ c₂ b l C : ℝ}

theorem trial_steps (a : Plan F) (c₂ : ℝ) (n : ℕ) :
    TrialSearch.steps a.t n (dyadic c₂ n) ≤ n := by
  have hh := mul_le_mul_of_nonneg_right a.steps
    (show 0 ≤ (n:ℝ)*dyadic c₂ n^2 by positivity)
  apply Nat.floor_le_of_le
  linarith only [hh,mul_le_mul_of_nonneg_left
    (pow_le_one₀ (dyadic_pos c₂ n).le (dyadic_le_one c₂ n) (n := 2))
    (Nat.cast_nonneg n)]

variable [NeZero ℓ]

/-- The reported slot is present, satisfies the strict profile bound
and gives an accurate covariance in the same run of the search. -/
def accepted (a : Plan F) (N : ℕ) (Λ c₂ C : ℝ) (P : Population ℓ) (w : a.Data n p) : Prop :=
  N ≤ n ∧ a.returned Λ c₂ P w ∧
    |a.output Λ c₂ w - P.covariance| ≤ C*√(rate n)

theorem accepted_measurable (a : Plan F) (P : Population ℓ) :
    MeasurableSet {w : a.Data n p | accepted a N Λ c₂ C P w} :=
  (MeasurableSet.const _).inter ((a.returned_measurable Λ c₂ P).inter
    (measurableSet_le (continuous_abs.measurable.comp
      ((a.measurable Λ c₂).sub measurable_const)) measurable_const))

theorem trial_probability (a : Plan F) (P : Population ℓ) (i : CandidateNet.Info)
    (hc : 1 ≤ c₂) (hn : 0 < n) (hp : Probe.Side n p b) (hP : P ∈ F.atLevel l)
    (hl : c₂*rate n ≤ l-1) (hu : l ≤ Λ)
    (h : M ≤ n → N ≤ n ∧ a.Valid Λ c₂ b n ∧ Valid P n) :
    let C := enlarge (a.factor c₂) M
    let f := single a N Λ c₂
    1-C/(n:ℝ)^2 ≤ (GraphSample.law P 1 n p ⊗ₘ (f i n p).random).real
      {w | accepted a N Λ c₂ C P w} := by
  intro C f
  by_cases he : M ≤ n
  · obtain ⟨hN,hv,hvalid⟩ := h he
    have hr : rate n = Replicate.rho n := (Replicate.rho_eq hn).symm
    rw [hr] at hl
    have := (hv.bound p hp P l hP hl hu).1
    have := observed_probability P hP hvalid 1 p
    have hh : a.factor c₂ ≤ C := le_add_of_nonneg_right (sq_nonneg _)
    have hK : a.K+1+ℓ ≤ C := (le_max_left _ _).trans hh
    have hlaw : GraphSample.law P 1 n p ⊗ₘ (f i n p).random = a.sample P n p := by
      change GraphSample.law P 1 n p ⊗ₘ
        (if N ≤ n then Kernel.const _ (seedLaw ℓ n p a.k a.B₂)
         else Kernel.const _ (Measure.dirac (default : TrialSearch.Seed ℓ n p a.k a.B₂))) =
        (GraphSample.law P 1 n p).prod (seedLaw ℓ n p a.k a.B₂)
      rw [ite_eq_left hN,Measure.compProd_const]
    rw [hlaw]
    refine (sub_le_sub_left (div_le_div_of_nonneg_right hK (sq_nonneg _)) _).trans
      ((hv.probability hp hP hl hu).trans (measureReal_mono ?_))
    intro w hw
    refine ⟨hN,hv.returns hw,?_⟩
    rw [hr]
    exact (hv.covariance hc hP hw).trans (mul_le_mul_of_nonneg_right hh (sqrt_nonneg _))
  have hle : (n:ℝ) ≤ M := by exact_mod_cast (lt_of_not_ge he).le
  have hr : 1 ≤ C/(n:ℝ)^2 := by
    rw [le_div_iff₀ (by positivity),one_mul]
    exact le_trans (pow_le_pow_left₀ (by positivity) hle 2)
      (le_add_of_nonneg_left (a.factor_pos c₂).le)
  exact (sub_nonpos.mpr hr).trans measureReal_nonneg

/-- Lemma 14 in Lean, Lemma 15 in the paper. The design, cutoff and cost
polynomial are chosen before the scalar threshold input. The statistical
constant is allowed to depend on the prescribed separation. -/
theorem lemma14 {ℓ : ℕ} (F : Classes ℓ) {b Λ : ℝ} (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    ∃ (a : Plan F) (v : Constants) (N A d : ℕ),
      (∀ c₂ : ℝ, ProbabilityLaws F (single a N Λ c₂)) ∧
      (∀ n : ℕ, ∃ h : N ≤ n → Ready n a.k a.B₂, ∀ (p : ℕ) (c₂ : ℝ)
        (Y : TrialSearch.Raw n p) (z : TrialSearch.Seed ℓ n p a.k a.B₂),
          let r := five v N a.k a.B₁ a.B₂ a.K Λ c₂ a.t h Y z
          r.safe ∧ r.value.1 = (if N ≤ n then a.slot Λ c₂ (Y,z) else none) ∧
          (∀ i, r.value.2 = (single a N Λ c₂ i n p).output (Y,z)) ∧
          r.work ≤ A*(n+p+1)^d) ∧
      ∀ᶠ c₂ : ℝ in atTop, ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, 0 < n → ∀ p, Probe.Side n p b → ∀ (P : Population ℓ) (l : ℝ),
          P ∈ F.atLevel l → c₂*(log n/n)^(1/3:ℝ) ≤ l-1 → l ≤ Λ →
          MeasurableSet {w : a.Data n p | accepted a N Λ c₂ C P w} ∧
          ∀ i, 1-C/(n:ℝ)^2 ≤ (GraphSample.law P 1 n p ⊗ₘ (single a N Λ c₂ i n p).random).real
            {w | accepted a N Λ c₂ C P w} := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨a,ha⟩ := GraphClustering.lemma14 F hb hΛ
  have hB : 0 < a.B₂ := (CandidateNet.limits F).2.2.trans (a.setup.lower.trans a.middle)
  obtain ⟨A,d,hprogram⟩ := UniformFive.full F a.B₁ a.K Λ hΛ hB a.upper a.t a.k
  obtain ⟨N,hN⟩ := eventually_atTop.1 hprogram
  refine ⟨a,constants F,N,2*N+11+A,d+1,fun _ => probability_laws F _,?_,?_⟩
  · intro n
    let h : N ≤ n → Ready n a.k a.B₂ := fun e => (hN n e).choose
    refine ⟨h,fun p c₂ Y z => ?_⟩
    apply five_correct (A := A) (d := d)
    intro e
    obtain ⟨hw,hq⟩ := (hN n e).choose_spec p c₂ (trial_steps a c₂ n)
    simp only [Five.code_eq,Five.evaluate_eq]
    exact ⟨hw,(hq Y z).1,Prod.ext (hq Y z).2.1 (hq Y z).2.2⟩
  filter_upwards [ha] with c₂ hc
  obtain ⟨M,hM⟩ := eventually_atTop.1 ((eventually_ge_atTop N).and (hc.2.and (eventually_valid F)))
  refine ⟨enlarge (a.factor c₂) M,enlarge_pos (a.factor_pos _) M,?_⟩
  intro n hn p hp P l hP hl hu
  refine ⟨accepted_measurable a P,fun i => ?_⟩
  exact trial_probability (N := N) (M := M) a P i hc.1 hn hp hP hl hu
    (fun e => ⟨(hM n e).1,(hM n e).2.1.1,(hM n e).2.2 l P hP⟩)

end GraphClustering.UniformTotal
end
