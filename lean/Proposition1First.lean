module

public import PropOneNullSign
public import PropOneNullDecay

/-! Impossibility of label recovery up to and including the critical level. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


/-- Uniform version of Proposition 1(i). The size threshold and the allowed excess
above one are independent of the estimator, of the number of classes and of the
individual populations. -/
theorem no_recovery (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (he : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b →
      ∀ ℓ, ∀ [NeZero ℓ], ∀ P : Population ℓ, Range P δ T → level P ≤ 1 + α →
      ∀ A : Estimator n p, ∀ [IsMarkovKernel A], meanOverlap P A ≤ ε := by
  let e := min (ε/4) (1/2)
  have he₀ : 0 < e := by unfold e; positivity
  have he₁ : e < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1:ℝ)/2 < 1)
  have he₂ : e ≤ ε/4 := min_le_left _ _
  obtain ⟨_,_,h25⟩ := lemma25_recovery hd ht hb he₀ he₁
  obtain ⟨α,hα,hdec⟩ := bad_moment hd ht hb he₀ he₁ (show 0 < e^2 by positivity)
    (show 0 < e^2 by positivity)
  refine ⟨α,hα,?_⟩
  filter_upwards [h25,hdec] with n hn hsmall
  intro p hp ℓ _ P h hlevel A _
  obtain ⟨hg,hc⟩ := hn p hp ℓ P h
  obtain ⟨hp',hbound⟩ := hsmall p hp
  exact (overlap_bound hp.hn hp' he₀ he₁ hg hc (hbound ℓ P h hlevel _ hg hc) A).trans
    (by linarith only [he₂])

/-- Proposition 1(i) for arbitrary varying laws and randomized sign estimators.
The level condition means that its positive excess above one tends to zero. -/
theorem proposition1_i (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b)
    (p ℓ : ℕ → ℕ) [∀ n, NeZero (ℓ n)] (P : ∀ n, Population (ℓ n))
    (A : ∀ n, Estimator n (p n)) [∀ n, IsMarkovKernel (A n)]
    (hp : ∀ᶠ n in atTop, Side n (p n) b)
    (h : ∀ᶠ n in atTop, Range (P n) δ T)
    (hlevel : ∀ α : ℝ, 0 < α → ∀ᶠ n in atTop, level (P n) ≤ 1 + α) :
    Tendsto (fun n => meanOverlap (P n) (A n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨α,hα,hn⟩ := no_recovery hd ht hb (half_pos he)
  filter_upwards [hn,hp,h,hlevel α hα] with n h₁ h₂ h₃ h₄
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (show 0 ≤ meanOverlap (P n) (A n) from
    ENNReal.toReal_nonneg)]
  exact (h₁ _ h₂ _ _ h₃ h₄ (A n)).trans_lt (half_lt_self he)

end GraphClustering.Recovery
end
