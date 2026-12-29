module

public import ArcLower

/-! A sharp minimax limit and an attainment principle for rules on the original observations. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Early GraphClustering.Interval GraphClustering.Cube GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {i j : Fin ℓ} {U : Set (Cube.Coords ℓ)} {z x : Point i j g}
variable {r a u δ₀ B₀ B₁ B₂ b α w ξ T : ℝ} {levels : ℕ → ℝ}
variable {h : Region P a u U z r K}


/-- Worst error of a fixed rule at the prescribed dimensions. -/
def fixedRisk (F : Classes ℓ) (g : Given) (f : GraphSample.Rule m) (n p : ℕ) (l t : ℝ) :=
  ⨆ P, ⨆ _ : P ∈ F.atLevel l,
    failure (law P m n p) (f (CandidateNet.supplied g P) n p) P.covariance t

omit [NeZero ℓ] in
theorem tail_le_fixed (F : Classes ℓ) (g : Given) (f : GraphSample.Rule m) (n p : ℕ) (l t : ℝ) :
    tail F g m n p l t ≤ fixedRisk F g f n p l t :=
  iInf_le _ (fun a => f a n p)

omit [NeZero ℓ] in
theorem fixed_le_risk (F : Classes ℓ) (g : Given) (f : GraphSample.Rule m)
    (hp : Probe.Side n p b) (l t : ℝ) :
    fixedRisk F g f n p l t ≤ risk F g f b n l t :=
  le_iSup_of_le p (le_iSup_of_le hp le_rfl)

omit [NeZero ℓ] in
theorem attains (F : Classes ℓ) (hm : m = 2 * dimension ℓ g) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1) {ps : ℕ → ℕ} (hp : ∀ᶠ n in atTop, Probe.Side n (ps n) b)
    {f : GraphSample.Rule m}
    (hf : limsup (fun n => risk F g f b n (levels n) (threshold α levels n)) atTop ≤ curve α) :
    Tendsto (fun n => tail F g m n (ps n) (levels n) (threshold α levels n))
      atTop (𝓝 (curve α)) ∧
    Tendsto (fun n => fixedRisk F g f n (ps n) (levels n) (threshold α levels n))
      atTop (𝓝 (curve α)) := by
  have ht := arc_lower F hm hb hl hu hα hα' hp
  have hr : limsup (fun n => fixedRisk F g f n (ps n) (levels n)
      (threshold α levels n)) atTop ≤ curve α :=
    (limsup_le_limsup (hp.mono fun _ h => fixed_le_risk F g f h _ _)).trans hf
  have he : ∀ᶠ n in atTop, tail F g m n (ps n) (levels n) (threshold α levels n) ≤
      fixedRisk F g f n (ps n) (levels n) (threshold α levels n) :=
    Eventually.of_forall fun _ => tail_le_fixed F g f _ _ _ _
  exact ⟨tendsto_of_le_liminf_of_limsup_le ht ((limsup_le_limsup he).trans hr),
    tendsto_of_le_liminf_of_limsup_le (ht.trans (liminf_le_liminf he)) hr⟩

theorem below_window (hl : Tendsto levels atTop (𝓝 1))
    (hu : ∀ᶠ n in atTop, levels n ≤ 1) : CandidateNet.Window levels 1 := by
  refine ⟨hl,hu.mono fun n hn => ?_⟩
  rw [max_eq_right (sub_nonpos.mpr hn),one_mul]
  exact Real.rpow_nonneg (div_nonneg (log_natCast_nonneg n) (Nat.cast_nonneg n)) _

end GraphClustering.GraphSample
end
