module

public import EarlyJoint

/-! Assembly of the early-event estimate on a common prior and a common family of measurable experiments. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cube GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology NNReal ENNReal ContDiff RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c ξ b η α L : ℝ}
variable {h : Region P a u U z r K} {m n p k : ℕ} {levels : ℕ → ℝ}
variable [NeZero ℓ] {w : ℝ}


theorem joint_bound (hij : i < j) (hm : m = 2*dimension ℓ g)
    (e : Limits h δ T δ₀ B₀ B₁ B₂) (hb : 1 ≤ b)
    (hl : Tendsto levels atTop (𝓝 1)) (hu : ∀ᶠ n in atTop, levels n ≤ 1)
    (hα : 0 < α) (hα' : α < 1) (hw : 0 < w) (hξ : 0 < ξ) (hξ' : ξ < 1) :
    ∀ᶠ n in atTop, ∀ p, Probe.Side n p b →
      earlySuccess h m n p B₂ (levels n) α w ≤ ENNReal.ofReal (5*ξ) ∧
      ∀ f : Estimator (View (Likelihood.Visible n ℓ) m n p), ∀ y : ℝ≥0∞,
        (∀ᵐ x ∂uniform z r,
          GraphSample.failure (graphView (h.pop (levels n) x) m n p) f
            (h.pop (levels n) x).covariance (exp (-α*clock (levels n) n)) ≤ y) →
        target α w ξ ≤ y + ENNReal.ofReal (5*ξ) := by
  have hm' := nonzero hij hm
  let _ : NeZero m := ⟨hm'.ne'⟩
  let _ := uniform_prob z h.radius
  obtain ⟨D,c,hD,hc,t,_,ha⟩ := with_guarantee m hb e
  obtain ⟨A,hA⟩ := ha.exists
  let M := Likelihood.sizeCost δ T b (ξ/m)
  obtain ⟨hM,hvalid⟩ := hA 1 zero_lt_one le_rfl levels (critical_below hl hu) ξ hξ hξ'
    1 zero_lt_one
  let W := graphBound b δ T D
  have hb' : b ≤ W := (graph_limits b δ T D).2.1
  have hW := hb.trans hb'
  let C := envelope W D c M
  have hC : W^2 ≤ C := le_max_left _ _
  obtain ⟨η,H,hη,hw',_,htyp⟩ := choose_bins hm' hl hW hα hα' hw hξ
  obtain ⟨B,hB,gr,hgr⟩ := grids hij e
  have hprec := precision_ready W hD hc hM hl
  have htr := test_ready hm hm' hW hC hl hα hα' hη H hξ
  have hbound := eventually_bounds hm hm' hl hu hα hα' hη hξ t (cubeCost i j g r K)
    A M 1 H (coeff m B)
  have hmass := score_ahead hm' hl hW hα hα' w hξ
  filter_upwards [hvalid,hprec,htr,hbound,htyp,hmass,hu,
    hl.eventually_const_le (by norm_num : (1:ℝ)/2 < 1),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (12*Reference.cap δ T))]
    with n hv hd hr hvb hty hms hu₁ hl₁ hn
  intro p hp
  let _ := probContext P n
  have hs := Replicate.Side.mono hp hb'
  have hu₂ : levels n ≤ 2 := by linarith only [hu₁]
  obtain ⟨hvl,hg⟩ := hv p hp
  let E := graph h (levels n) n p δ T B₁ B₂ D c (ξ/m)
  have hpr := graph_process e hl₁ hu₂ hn D c (ξ/m) p
  have hsel : ∀ᵐ x ∂uniform z r, Selected (E x)
      (fun y => graphH (h.pop (levels n) y) B₂) gr m W C (levels n) := by
    filter_upwards [in_cube z r] with x hx
    exact choose_near e hgr hx hp.hn hl₁ hu₁ (hg x _) hd m b
  have hdet := detection_of_selected (q := graphContext P n) hm hW hC hs hη (hr p hs)
    hB hgr.count hsel
  have hwg : ∀ᵐ x ∂uniform z r, Weights (E x) W :=
    (in_cube z r).mono fun x hx => graph_weights e hl₁ hu₂ hx b D c (ξ/m) n p
  have ht : ∀ᵐ x ∂uniform z r, Typical (E x) m (levels n) α η H ξ :=
    hwg.mono fun _ hx => typical_of_weights hx hs hξ (hty p hs)
  have he := win_bound hvl hpr (measurable_pi_apply Cube.first) hdet ht hvb hξ hη hw'
  refine ⟨(early_eq h m n p B₂ (levels n) α w δ T B₁ D c (ξ/m)).trans_le he,?_⟩
  intro f y hf
  refine le_trans (prior_mass_le (μ := uniform z r) hpr f (levels n) α w
    (exp (-α*clock (levels n) n)) Interval.coord (y := y) ?_ ?_) (add_le_add le_rfl he)
  · filter_upwards [hvl.family.laws,hwg] with x hx hx'
    exact win_mass hx.2 hx' hs (hms hs)
  · filter_upwards [hf,in_cube z r] with x hx hx'
    rw [h.target hx'] at hx
    exact hx

end GraphClustering.Early
end
