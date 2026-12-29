module

public import LikelihoodPaperField
public import PressurePaperCombine

/-! The angular likelihood with separate central and distant fields. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Paper

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



open GraphClustering.Likelihood.Original
variable {A C D q r J ε : ℝ}


open GraphClustering.Pressure.Original GraphClustering.PairCount

/-- The truncation, histogram estimate and pressure integral at a fixed
angular coordinate. The rate is independent of the empirical tolerance. -/
theorem fields (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) :
    ∃ r : ℝ, 0 < r ∧ Fields δ T b r := by
  have hb' := zero_lt_one.trans_le hb
  have hB : 0 < 4*b := by positivity
  have hd₀ := uniformRate_pos hd ht (max 1 (artanh (1-δ)))
  have hγ := half_pos (coefficientMin_pos hd ht)
  refine ⟨_,Pressure.Paper.rate_pos hd hB hd₀ hγ,?_⟩
  intro K J hk hj
  obtain ⟨A,hA,hu⟩ := Pressure.Paper.postMean_split hd hB (show 0 < K/√δ by positivity)
    (show 0 < T+1 by positivity) hd₀ hγ (fieldCost_nonneg hd hj)
  let d := uniformRate δ T (max 1 (artanh (1-δ)))
  let W := lossScale (fieldCost δ J) d
  have hw : 0 ≤ W := lossScale_nonneg (fieldCost_nonneg hd hj) _
  refine ⟨A,W,hA,hw,?_⟩
  filter_upwards [hu] with n hn
  intro p ℓ _ P Q U H w v s h hU hE hw₁ hv u hm hdg
  have hready := s.rows.ready h
  obtain ⟨δ₀,hδ₀,hX⟩ := h.left.box
  obtain ⟨hl₁,hl₂,_,_,hg,hsg⟩ := s.rows.window h.left (hU.good _ hm)
  obtain ⟨b₀,g,hcut,hc⟩ := Pressure.choose_cut hready.toPairParams hready.self (beta P Q n w v)
  have hpost := hn hready.toPairParams hδ₀ hX h.left.admissible hg hsg hl₁ hl₂
    (pairs_eq hdg) hcut hc (cols_bound s) (beta_bound s h hw₁ hv)
    (population_law h) (population_rate h _)
    (integrated_point h (hE u hm).1 (hE u hm).2 hj s.radial.hn hcut.1)
  exact hpost.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (Original.gain_bound s h hw₁ hv hw)) (by positivity)))

theorem estimates (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) :
    ∃ q r : ℝ, 0 < q ∧ 0 < r ∧ AngularEstimate δ T b q r := by
  obtain ⟨r,hr,hf⟩ := fields hd ht hb
  exact ⟨min (δ/4) (r/2),r,lt_min (by positivity) (by positivity),hr,angular hd hb hr hf⟩

end GraphClustering.Likelihood.Paper
end
