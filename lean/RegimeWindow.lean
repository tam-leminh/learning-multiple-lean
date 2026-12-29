module

public import RegimeThreshold

/-! Consistency at each fixed tolerance is equivalent to reaching the minimum number of networks in the window. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cube GraphClustering.Interval GraphClustering.Few
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {B₁ B₂ b α : ℝ} {levels : ℕ → ℝ} {k : ℕ} {S : CandidateNet.Setup F B₁}

variable {i j : Fin ℓ} {U : Set (Cube.Coords ℓ)} {z : Point i j g}
variable {r a u c : ℝ} {ps : ℕ → ℕ}


def Consistent (F : Classes ℓ) (g : Given) (f : Rule m) (ps : ℕ → ℕ) (levels : ℕ → ℝ) :=
  ∀ t : ℝ, 0 < t → Tendsto (fun n => fixedRisk F g f n (ps n) (levels n) t) atTop (𝓝 0)

omit [NeZero ℓ] in
theorem ArcBound.consistent {f : Rule m} (hf : ArcBound F g f) (hb : 1 ≤ b)
    (hs : ∀ᶠ n in atTop, Probe.Side n (ps n) b) (hc : 0 < c)
    (hw : CandidateNet.Window levels c) : Consistent F g f ps levels := by
  intro t ht
  have hp := MatrixSearch.General.uniform_consistency (clock_inf hw.1)
    (fun n => risk_antitone F g f b n (levels n)) (hf b hb c hc levels hw) ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hp
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hs] with n hn
  exact fixed_le_risk F g f hn _ _

omit [NeZero ℓ] in
theorem consistent_tail {f : Rule m} (hf : Consistent F g f ps levels) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n => tail F g m n (ps n) (levels n) t) atTop (𝓝 0) :=
  fun _ ht => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf _ ht)
    (fun _ => bot_le) (fun _ => tail_le_fixed F g f _ _ _ _)

theorem no_limit (R : ℕ → ℝ → ℝ≥0∞) (h : ∀ ε : ℕ → ℝ, (∀ n, 0 < ε n) →
    Tendsto ε atTop (𝓝 0) → Tendsto (fun n => R n (ε n)) atTop (𝓝 1)) :
    ¬ ∀ t : ℝ, 0 < t → Tendsto (fun n => R n t) atTop (𝓝 0) := by
  intro hs
  let e := fun k : ℕ => 1/((k:ℝ)+1)
  have he (k : ℕ) : 0 < e k := by unfold e; positivity
  let f := fun k n : ℕ => 1 - R n (e k)
  have hf (k : ℕ) : liminf (f k) atTop = 1 := by
    have ht := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) (hs _ (he k))
      (Or.inr ENNReal.zero_ne_top)
    rw [tsub_zero] at ht
    exact ht.liminf_eq
  have hm : (⨅ k, liminf (f k) atTop) = 0 := by
    apply diagonal_zero
    intro v hv
    have ht := h (e ∘ v) (fun n => he _) (tendsto_one_div_add_atTop_nhds_zero_nat.comp hv)
    have hd := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) ht (Or.inr ENNReal.one_ne_top)
    rw [tsub_self] at hd
    exact hd
  simp [hf] at hm

end GraphClustering.GraphSample
end
