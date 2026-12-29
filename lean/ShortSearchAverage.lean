module

public import ShortSearchConditional
public import GraphRetainRate

/-! Integration over the pooled graphs, the retained source variables and the auxiliary draws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open Degree LocalLaw Inference CandidateNet Replicate GraphInputs GraphSearch

variable {ℓ m n p : ℕ} [NeZero ℓ] [NeZero m] {F : Classes ℓ}
variable {P : Population ℓ} {B₁ B₂ C D K r b : ℝ} {g : Cube.Given} {S : Setup F B₁}
variable {vs : Fin m → PairTest.Vertex n ℓ} {ws : Fin m → Fin p → ℝ}

theorem rate_add (hn : 0 < n) (ht : 1 ≤ clock 1 n) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hK : C + D ≤ K) (hr : 0 < r) (hr' : r ≤ 1) :
    ENNReal.ofReal (C / n) + ENNReal.ofReal (D * (1 + log (1/r)) / √(clock 1 n)) ≤
      ENNReal.ofReal (K * (1 + log (1/r)) / √(clock 1 n)) := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ht' : 0 < clock 1 n := by linarith
  have hsn : √(clock 1 n) ≤ n := by
    refine sqrt_le_iff.mpr ⟨hn'.le, (clock_bound hn 1).trans ?_⟩
    nlinarith [Real.log_le_sub_one_of_pos hn',sq_nonneg ((n:ℝ)-1)]
  have hq := log_nonnegative hr hr'
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C * (1 + log (1/r)) / √(clock 1 n) + D * (1 + log (1/r)) / √(clock 1 n) :=
      add_le_add_left ((div_le_div_of_nonneg_left hC (by positivity) hsn).trans
        (div_le_div_of_nonneg_right (by nlinarith) (sqrt_nonneg _))) _
    _ ≤ _ := by
      rw [← add_div,← add_mul]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
        (by positivity)) (sqrt_nonneg _)

theorem average (S : Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hm : m = 2 * Cube.dimension ℓ g) (hb : 1 ≤ b) :
    ∃ U ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b → ∀ P ∈ F.atLevel 1,
      let μ := (GraphSample.law P m n p).prod (iid m (GraphSample.coins n))
      μ (GraphSample.complete F ⁻¹' inaccurate S B₂ g P U) ≤ ENNReal.ofReal (U / n) ∧
      ∀ r : ℝ, 0 < r → r ≤ 1 → μ (GraphSample.complete F ⁻¹' deviation S B₂ g P r) ≤
        ENNReal.ofReal (U * (1 + log (1/r)) / √(clock 1 n)) := by
  obtain ⟨C,K,_,hK,H,hH,hret⟩ :=
    GraphRetain.retain_rate m S hB hB' hb zero_lt_one certain_window g
  obtain ⟨D,hD,hmain⟩ := graph_bound S B₂ g hm C hK
  let U := max (S.targetRate C) (H+D)
  have hD' : H + D ≤ U := le_max_right _ _
  have hHU := (le_add_of_nonneg_right hD).trans hD'
  have hU := hH.trans hHU
  refine ⟨U,hU,?_⟩
  filter_upwards [hret,hmain,stop_eventually (Cube.dimension ℓ g),eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*F.R^2/F.δ))]
    with n hr hc ht hn hN
  intro p hs P hP
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  obtain ⟨hprob,E,hE,he,hgood⟩ := hr p hs P hP
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  constructor
  · have hl := ht.2.2.1.trans (last_search hn ht.1)
    refine (GraphSample.transfer F F.positive (F.box P.η hP.1) hN
      (measurable_inaccurate S B₂ g P U) hE he (ε := 0) ?_).trans ?_
    · intro x hx
      obtain ⟨hq,hctl⟩ := hgood x hx
      have hempty : (GraphSample.display P x ⁻¹' inaccurate S B₂ g P U) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr fun z hz' => ?_
        have h := accuracy (vs := fun i => (x i).2) (ws := fun i => (x i).1.ofLp)
          hP hq hctl hl hU (le_max_left _ _)
          (features P.ν (fun i => (x i).2) (fun i => (x i).1.ofLp) z)
        exact h.not_gt hz'
      rw [hempty,measure_empty]
    rw [add_zero]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hHU (by positivity))
  intro r hr hr'
  apply le_trans _ (rate_add hn ht.1 (zero_le_one.trans hH) hD hD' hr hr')
  apply GraphSample.transfer F F.positive (F.box P.η hP.1) hN
    (measurable_deviation S B₂ g P r) hE he
  intro x hx
  obtain ⟨hq,hctl⟩ := hgood x hx
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal
    (hc P hP (fun i => (x i).2) (fun i => (x i).1.ofLp) hq hctl r hr hr')

end GraphClustering.ShortSearch
end
