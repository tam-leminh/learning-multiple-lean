module

public import TrialPlan

/-! Lemma 14. The first accepted fitted profile on one observed network. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open Degree LocalLaw Inference

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
    {B₁ B₂ C D c l b Λ K r B R r₀ c₂ : ℝ} {t : Params}

variable {a : Plan F}

/-- A usable probability form of the simultaneous event. -/
theorem Plan.Valid.probability (h : a.Valid Λ c₂ b n)
    (hs : Probe.Side n p b) (hP : P ∈ F.atLevel l)
    (hl : c₂*rho n ≤ l-1) (hu : l ≤ Λ) :
    1 - (a.K+1+ℓ)/(n:ℝ)^2 ≤ (a.sample P n p).real {w | a.Verified Λ c₂ P l w} := by
  obtain ⟨hp,he⟩ := h.bound p hs P l hP hl hu
  have hK := a.cap
  have hc : 0 ≤ (a.K+1+ℓ)/(n:ℝ)^2 := div_nonneg (by linarith) (sq_nonneg _)
  have hr : (a.sample P n p).real {w | a.Verified Λ c₂ P l w}ᶜ ≤ (a.K+1+ℓ)/(n:ℝ)^2 :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hc)
  rw [measureReal_compl (a.verified_measurable Λ c₂ P l),probReal_univ] at hr
  linarith

/-- Acceptance, accurate fit and a strict profile guarantee on the raw
sample and the same independent seed used for the covariance estimate. -/
def Plan.returned (a : Plan F) (Λ c₂ : ℝ) (P : Population ℓ) (w : a.Data n p) : Prop :=
  let ξ := CandidateNet.fit F (w.1.1 0)
  ∃ i, a.slot Λ c₂ w = some i ∧
    keep F a.B₁ ξ i.2 ∧ dist ξ P.η ≤ a.K*CandidateNet.noise n ∧
    CandidateNet.gap P.η P.triple ξ (candidate ξ i.2) < 2*√(c₂*rho n)

theorem Plan.returned_measurable (a : Plan F) (Λ c₂ : ℝ) (P : Population ℓ) :
    MeasurableSet {w : a.Data n p | a.returned Λ c₂ P w} := by
  let f := fun g : Graph n => fun j : Option (Slot ℓ n) =>
    let ξ := CandidateNet.fit F g
    ∃ i, j = some i ∧ keep F a.B₁ ξ i.2 ∧ dist ξ P.η ≤ a.K*CandidateNet.noise n ∧
      CandidateNet.gap P.η P.triple ξ (candidate ξ i.2) < 2*√(c₂*rho n)
  exact (measurable_complete F) (measurable_event F a.B₁ a.B₂ a.K Λ (dyadic c₂ n) a.t f)

theorem Plan.Valid.returns (h : a.Valid Λ c₂ b n) {w : a.Data n p}
    (hw : a.Verified Λ c₂ P l w) : a.returned Λ c₂ P w := by
  obtain ⟨hf,_,i,hi,hk,hg,_⟩ := hw
  exact ⟨i,hi,hk,hf,hg.trans_le (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt (by linarith [h.upper,h.positive])) (by norm_num))⟩

theorem Plan.Valid.selection (h : a.Valid Λ c₂ b n)
    (hs : Probe.Side n p b) (hP : P ∈ F.atLevel l)
    (hl : c₂*rho n ≤ l-1) (hu : l ≤ Λ) :
    1 - (a.K+1+ℓ)/(n:ℝ)^2 ≤ (a.sample P n p).real {w | a.returned Λ c₂ P w} := by
  have := (h.bound p hs P l hP hl hu).1
  exact (h.probability hs hP hl hu).trans
    (measureReal_mono fun _ hw => h.returns (l := l) hw)

end GraphClustering.TrialSearch

namespace GraphClustering

open Inference LocalLaw TrialSearch

/-- Lemma 14. The class search plan works for every sufficiently large
fixed c₂. The level upper bound Λ is arbitrary and fixed. -/
theorem lemma14 {ℓ : ℕ} (F : Classes ℓ) {b Λ : ℝ} (hb : 1 ≤ b) (hΛ : 1 ≤ Λ) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    ∃ a : Plan F, ∀ᶠ c₂ : ℝ in atTop, 1 ≤ c₂ ∧ ∀ᶠ n : ℕ in atTop,
      a.Valid Λ c₂ b n ∧ ∀ p, Probe.Side n p b → ∀ (P : Population ℓ) (l : ℝ),
        P ∈ F.atLevel l → c₂*rho n ≤ l-1 → l ≤ Λ →
          1 - (a.K+1+ℓ)/(n:ℝ)^2 ≤ (a.sample P n p).real {w | a.returned Λ c₂ P w} := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  obtain ⟨a,ha⟩ := plan_exists F hb hΛ
  refine ⟨a,?_⟩
  filter_upwards [ha] with c₂ h
  refine ⟨h.1,?_⟩
  filter_upwards [h.2] with n hn
  exact ⟨hn,fun _ hs _ _ hP hl hu => hn.selection hs hP hl hu⟩

end GraphClustering
end
