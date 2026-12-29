module

public import RiskPrior

/-! A fixed tolerance forces average error of order at least inverse square root of the clock. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.Cycle GraphClustering.Early GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {ℓ : ℕ} [NeZero ℓ] {i i' : Fin ℓ} {g : Cube.Given} {P : Population ℓ}
variable {S : Set (Cube.Coords ℓ)} {z x y : Cube.Point i i' g}
variable {δ δ₀ B₀ B₁ B₂ M s₀ u₀ : ℝ}
variable {h : Region P s₀ u₀ S z r M}
variable {t : Probe.Design (graphBound B δ T D) (probeTolerance (δ/4))}


theorem fixed [NeZero m] (h : Region P s₀ u₀ S z r M)
    (hm : m = 2 * dimension ℓ g) (hB : 1 ≤ B) :
    ∃ ε c : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < c ∧ ∀ᶠ n in atTop, ∀ p, Probe.Side n p B →
      ∀ f : Estimator (View (Likelihood.Visible n ℓ) m n p),
        ENNReal.ofReal (c/√(clock 1 n)) ≤
          ∫⁻ x, GraphSample.failure (graphView (h.pop 1 x) m n p) f
            (h.pop 1 x).covariance ε ∂uniform z r := by
  let _ := uniform_prob z h.radius
  obtain ⟨δ,T,δ₀,B₀,B₁,B₂,e⟩ := h.limits
  obtain ⟨D,d,hD,hd,t,_,ha⟩ := with_guarantee m hB e
  obtain ⟨A,hh,hA⟩ := (ha.and (large_A t m)).exists
  have hcrit : Critical (fun _ => 1) 1 := critical_below tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl)
  let ε₁ : ℝ := (1/2)/m
  obtain ⟨he,he'⟩ := per_law (m := m) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  obtain ⟨hC,hv⟩ := hh 1 zero_lt_one le_rfl (fun _ => 1) hcrit (1/2) (by norm_num)
    (by norm_num) 1 zero_lt_one
  let a := 100 + 8 * (m:ℝ)
  have h₂ : 32 ≤ a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) m]
  have h₂' : 0 < 2*a := by linarith
  have hW := (graph_limits B δ T D).2.1
  obtain ⟨b,hb,hr⟩ := RiskRetained.retained (NeZero.pos m) (hB.trans hW) h₂'
  obtain ⟨c,hc,hc'⟩ := hr b le_rfl
  obtain ⟨H,R,hH,hR,hs⟩ := sharp_family e hB hD hd hA he he' hC rfl
    (zero_le_one.trans hb.le) h₂ (1/2)
  obtain ⟨ε,hε,hε',hu⟩ := afford hm (le_refl a) hH hR h.prior.positive
    (by positivity : (0:ℝ) < c^2/16)
  have ht := clock_inf (levels := fun _ => 1) tendsto_const_nhds
  refine ⟨ε,c/2,hε,hε',by positivity,?_⟩
  filter_upwards [hv,hs,hu,hc' t,ht.eventually (eventually_gt_atTop 0),
    (Real.tendsto_sqrt_atTop.comp ht).eventually (eventually_ge_atTop c),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*Reference.cap δ T))]
    with n hv' hs' hu' hr' ht' hct hn
  intro p hp f
  have hV := hv' p hp
  let E := graph h 1 n p δ T B₁ B₂ D d ε₁
  have hp' := Replicate.Side.mono hp hW
  have hpr := graph_process e (by norm_num : (1:ℝ)/2 ≤ 1) (by norm_num) hn D d ε₁ p
  have hkeep : ∀ᵐ x ∂uniform z r,
      ENNReal.ofReal (c/√(clock 1 n)) ≤ sampling (E x) m (event (E x) m t 1 A
        (Paired.cutoff b (2*a))) := by
    filter_upwards [hV.1.family.laws,in_cube z r] with x hx hx'
    exact hr' le_rfl hx.2 hp' (graph_weights e (by norm_num) (by norm_num) hx' B D d ε₁ n p)
  have hm' := restricted hV.1 hpr hkeep hu' (hs' p hp hV)
  refine (small_failure hm' h.prior.target hε ht' hc hct f).trans_eq ?_
  apply lintegral_congr_ae
  filter_upwards [in_cube z r] with x hx
  rw [h.target hx]
  rfl

end GraphClustering.BoundaryRisk
end
