module

public import LikelihoodGuarantee
public import LikelihoodRanges
public import Lemma18

/-! Lemma 25 for the covariance class with the common mixed forms, and separately for recovery. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {ε : ℝ} {A : Set (Vertex n ℓ)}
variable {C r B₁ B₂ G d D c₀ : ℝ}


/-- The recovery restriction needs no lower bound on the weights, gaps or recovery parameter.
The number of propensity classes may also vary. -/
theorem lemma25_recovery (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    0 < sizeCost δ T b ε ∧ 0 < δ/4 ∧
    ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → ∀ ℓ, ∀ [NeZero ℓ], ∀ P : Population ℓ,
    ∀ h : Range P δ T,
      let U := chosen P δ T (tolerance δ T ε) (Set.univ : Set (Vertex n ℓ))
      Guarantee h Set.univ U ε (sizeCost δ T b ε) p ∧
      Comparison P P U U (radius ε) (sizeCost δ T b ε) (δ/4) p := by
  refine ⟨sizeCost_pos hd ht hb he he',by positivity,?_⟩
  filter_upwards [eventually_size hd ht hb (tolerance_pos δ T he) (radius_pos he he')]
    with n hn
  intro p hp ℓ _ P h U
  have hg := guarantee he he' (hn p hp) h MeasurableSet.univ (by simp)
  exact ⟨hg,comparison (hn p hp) h.self hg.restricted hg.restricted⟩

def mixed (P : Population ℓ) (n : ℕ) (B₁ B₂ G d D c₀ : ℝ) :=
  Path.Basis.walkSuccess P (fun _ : Graph n => P.η) B₁ B₂ G d D c₀

theorem excluded {μ : Measure (Vertex n ℓ)} [IsProbabilityMeasure μ]
    (hm : MeasurableSet A) (h : 1-ε ≤ μ.real A) :
    μ Aᶜ ≤ ENNReal.ofReal ε := by
  have hu : μ.real Aᶜ ≤ ε := by
    rw [measureReal_compl hm,measureReal_def,measure_univ,ENNReal.toReal_one]
    linarith
  have ht := ENNReal.ofReal_le_ofReal hu
  rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at ht

theorem mixed_at [NeZero ℓ] {δ₀ B₀ : ℝ} (hd : 0 < δ) (hs : 0 ≤ B₀)
    (h₀ : 0 < δ₀) (hT : δ₀ ≤ T) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (h₃ : B₂ < 1)
    (hG : 0 < G) (hd' : 0 < d) :
    ∃ D c₀, 0 < D ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ P : Population ℓ,
      Range P δ T → P.B ≤ B₀ → InBox δ₀ T P.η →
      MeasurableSet (mixed P n B₁ B₂ G d D c₀) ∧
      Empirical.law P n (mixed P n B₁ B₂ G d D c₀)ᶜ ≤ ENNReal.ofReal (ε/3) := by
  obtain ⟨D,c₀,hD,hc,hu⟩ := lemma18_true (ℓ := ℓ) h₀ hT B₀ B₁ B₂ δ G d 2 1
    hs h₁ h₂ h₃ hd hG hd' (by norm_num)
  refine ⟨D,c₀,hD,hc,fun ε he => ?_⟩
  filter_upwards [hu,eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (285/ε))] with n hn hn' he'
  intro P h hB hP
  obtain ⟨hp,hm,hb⟩ := hn P hP h.tau_hi hB h.signal
  have ht : 95*(n:ℝ)^(-(1:ℝ)) ≤ ε/3 := by
    rw [Real.rpow_neg (by positivity),Real.rpow_one,← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    linarith [(div_le_iff₀ he).mp he']
  let _ : IsProbabilityMeasure (Empirical.law P n) := hp
  exact ⟨hm,excluded hm ((sub_le_sub_left ht 1).trans hb)⟩

/-- One event for every population. The mixed form constants and the coefficient
of the distance penalty are chosen before the probability tolerance. For each
pair the original and further density bounds are pointwise in the angle. -/
theorem lemma25 [NeZero ℓ] {δ₀ B₀ : ℝ} (hd : 0 < δ) (hs : 0 ≤ B₀)
    (h₀ : 0 < δ₀) (hT : δ₀ ≤ T) (hb : 1 ≤ b)
    (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (h₃ : B₂ < 1) (hG : 0 < G) (hd' : 0 < d) :
    0 < δ/4 ∧ ∃ D c₀, 0 < D ∧ 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 →
    0 < sizeCost δ T b ε ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b →
      let A := fun P : Population ℓ => mixed P n B₁ B₂ G d D c₀
      let U := fun P => chosen P δ T (tolerance δ T ε) (A P)
      (∀ P : Population ℓ, ∀ h : Range P δ T, P.B ≤ B₀ → InBox δ₀ T P.η →
        Guarantee h (A P) (U P) ε (sizeCost δ T b ε) p) ∧
      (∀ P Q : Population ℓ, Partners P Q δ T → P.B ≤ B₀ → Q.B ≤ B₀ → InBox δ₀ T P.η →
        Comparison P Q (U P) (U Q) (radius ε) (sizeCost δ T b ε) (δ/4) p) := by
  obtain ⟨D,c₀,hD,hc,hu⟩ := mixed_at (ℓ := ℓ) hd hs h₀ hT h₁ h₂ h₃ hG hd'
  have ht := h₀.trans_le hT
  refine ⟨by positivity,D,c₀,hD,hc,fun ε he he' => ⟨sizeCost_pos hd ht hb he he',?_⟩⟩
  filter_upwards [hu ε he,
    eventually_size hd ht hb (tolerance_pos δ T he) (radius_pos he he')] with n hm hn
  intro p hp A U
  have hh (P : Population ℓ) (h : Range P δ T) (hB : P.B ≤ B₀) (hP : InBox δ₀ T P.η) :
      Guarantee h (A P) (U P) ε (sizeCost δ T b ε) p :=
    guarantee he he' (hn p hp) h (hm P h hB hP).1 (hm P h hB hP).2
  exact ⟨hh,fun P Q h hB hC hP => comparison (hn p hp) h (hh P h.left hB hP).restricted
    (hh Q h.right hC (h.same.symm ▸ hP)).restricted⟩

end GraphClustering.Likelihood
end
