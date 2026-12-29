module

public import PropOneNullAngles

/-! Uniform vanishing of the restricted second moment on pairs with positive sign overlap. -/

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


private theorem integrate_bound {f : ℝ → ℝ≥0∞} {C κ : ℝ} (hp : Side n p b)
    (hC : 0 < C) (hs : Supported p f) (hf : ∀ y, f y ≤ ENNReal.ofReal (2*C*exp (-κ*n)))
    (hd : (2*C*b)*n*exp (-κ*n) ≤ ε) : (∫⁻ y, f y) ≤ ENNReal.ofReal ε := by
  let c := 2*C*exp (-κ*n)
  have hc : 0 < c := by unfold c; positivity
  have hb : √(p:ℝ) ≤ b*n := by
    have hp₁ : (1:ℝ) ≤ p := by exact_mod_cast hp.hp
    refine le_trans ?_ hp.reverse
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_sqrt (by positivity)]
    exact le_self_pow₀ hp₁ (by norm_num : (2:ℕ) ≠ 0)
  refine le_trans (b := ∫⁻ y : ℝ,
    (Set.Icc 0 (√p)).indicator (fun _ => ENNReal.ofReal c) y) ?_ ?_
  · refine lintegral_mono fun y => ?_
    by_cases hy : y ∈ Set.Icc 0 (√p)
    · rw [Set.indicator_of_mem hy]
      exact hf y
    · rw [hs y hy]
      exact zero_le
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Icc,sub_zero,← ENNReal.ofReal_mul hc.le]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hb hc.le).trans ?_)
  unfold c
  exact (by linarith only [hd])

theorem bad_moment (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b)
    (he : 0 < ε) (he' : ε < 1) {d m : ℝ} (hd' : 0 < d) (hm : 0 < m) :
    ∃ α : ℝ, 0 < α ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b →
      1 < p ∧ ∀ ℓ, ∀ [NeZero ℓ], ∀ P : Population ℓ, ∀ h : Range P δ T, level P ≤ 1+α →
      ∀ U : Set (Vertex n ℓ), Guarantee h Set.univ U ε (sizeCost δ T b ε) p →
      Comparison P P U U (radius ε) (sizeCost δ T b ε) (δ/4) p →
      (∫⁻ y, angleDensity P P U U (radius ε) (bad (p := p) d) y) ≤ ENNReal.ofReal m := by
  let u := (d/4) / quadCost δ T
  let ρ := (u*d/16)^2
  let α := ρ/(16*b)
  let κ := min (min (δ/4) (α*ρ)) (u*d/4)
  let C := sizeCost δ T b ε
  have hq := quadCost_pos hd ht
  have hu : 0 < u := by unfold u; positivity
  have hu' : quadCost δ T * u ≤ d/4 := (mul_div_cancel₀ _ hq.ne').le
  have hb' := zero_lt_one.trans_le hb
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hα : 0 < α := by unfold α; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  have hc := sizeCost_pos hd ht hb he he'
  have hk := tolerance_pos δ T he
  have hr := radius_pos he he'
  refine ⟨α,hα,?_⟩
  filter_upwards [eventually_size hd ht hb hk hr,eventually_root hα C,
    exponential_small hκ (2*C*b) hm] with n hn hN hsmall
  intro p hp
  have hs := hn p hp
  refine ⟨lt_of_lt_of_le (by decide : 1 < 3) hs.radial.three,?_⟩
  intro ℓ _ P h hl U hg hc'
  have hC : C / √n ≤ α := by
    have hn₀ := hp.hn
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < √n by positivity)
    rw [div_mul_cancel₀ _ (by positivity)]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < √n by positivity)
    rwa [mul_assoc α,Real.mul_self_sqrt (by positivity)]
  refine integrate_bound hp hc (hc'.support _) ?_ hsmall
  intro y
  rcases le_total (ρ*n) (y^2) with hy | hy
  · exact large_density hp hα (mul_div_cancel₀ ρ (by positivity : (16:ℝ)*b ≠ 0)).le
      hl hC hc hy (min_le_left _ _) hc' d
  · exact small_density hs h hg.restricted hu hd' hu' hy (min_le_right _ _)
      (constant_bounds hd ht hk hb hr).1

end GraphClustering.Recovery
end
