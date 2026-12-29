module

public import ArcPrior

/-! The early residual event gives the lower half of the arcsine limit for every allowed aspect sequence. -/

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


def threshold (α : ℝ) (levels : ℕ → ℝ) (n : ℕ) := exp (-α * clock (levels n) n)

def curve (α : ℝ) := ENNReal.ofReal (2 / π * arcsin √α)

omit [NeZero ℓ] in
theorem prior_bound (F : Classes ℓ) (hm : m = 2 * dimension ℓ g) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1) (hw : 0 < w) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    ∀ᶠ n in atTop, ∀ p, Probe.Side n p b →
      target α w ξ - ENNReal.ofReal (5*ξ) ≤ tail F g m n p (levels n) (threshold α levels n) := by
  have hsize := F.size
  let _ : NeZero ℓ := ⟨by omega⟩
  obtain ⟨i,j,hij,z,r,K,P,E,he,hp,h⟩ := prior_cube F g
  obtain ⟨δ,T,δ₀,B₀,B₁,B₂,e⟩ := h.limits
  filter_upwards [joint_bound hij hm e hb hl hu hα hα' hw hξ hξ',prior_kernel h m hl,
    hl.eventually_const_lt zero_lt_one] with n hn hk hl'
  intro p hs
  exact prior_to_tail he hp h hl' (hk p).2 (hn p hs).2

theorem price_limit (hα : 0 < α) (hα' : α < 1) :
    Tendsto (fun ξ => target α ξ ξ - ENNReal.ofReal (5*ξ)) (𝓝[>] (0:ℝ)) (𝓝 (curve α)) := by
  have hi : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have h1 := ENNReal.tendsto_ofReal
    (((SearchLimit.chance_continuous hα hα').tendsto 0).comp hi |>.sub hi)
  have h2 := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).sub hi)
  have h3 := ENNReal.tendsto_ofReal (hi.const_mul 5)
  have ht := ENNReal.Tendsto.sub (ENNReal.Tendsto.mul h1 (Or.inr ENNReal.ofReal_ne_top)
    h2 (Or.inr ENNReal.ofReal_ne_top)) h3 (Or.inr ENNReal.ofReal_ne_top)
  simpa only [SearchLimit.chance_zero hα hα',sub_zero,ENNReal.ofReal_one,mul_one,mul_zero,
    ENNReal.ofReal_zero,tsub_zero,Function.comp_def,id_eq,curve,Early.target] using ht

omit [NeZero ℓ] in
theorem arc_lower (F : Classes ℓ) (hm : m = 2 * dimension ℓ g) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1)
    {ps : ℕ → ℕ} (hp : ∀ᶠ n in atTop, Probe.Side n (ps n) b) :
    curve α ≤ liminf (fun n => tail F g m n (ps n) (levels n) (threshold α levels n)) atTop := by
  apply le_of_tendsto (price_limit hα hα')
  filter_upwards [eventually_mem_nhdsWithin,
    (show ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 from (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)] with ξ hξ hξ'
  refine le_liminf_of_le (h := ?_)
  filter_upwards [prior_bound F hm hb hl hu hα hα' hξ hξ hξ',hp] with n hn hp'
  exact hn (ps n) hp'

end GraphClustering.GraphSample
end
