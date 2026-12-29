module

public import RiskCubePair
public import RiskPairCutoffs
public import EarlyJoint

/-! Uniform improved shell prices for the likelihood on a full-measure subset of the prior cube. -/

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


def FixedSetup (h : Region P s₀ u₀ S z r M) (m n p : ℕ)
    (δ T B₁ B₂ D c ε B A C η : ℝ)
    (t : Probe.Design (graphBound B δ T D) (probeTolerance (δ/4))) : Prop :=
  Valid (uniform z r) (graphContext P n) (graph h 1 n p δ T B₁ B₂ D c ε) Interval.coord
    (cubeGap P) m (dimension ℓ g) t 1 (cubeCost i i' g r M) A η C 1 1 ∧
  ∀ x, ∀ hx : Reference.Range (h.pop 1 x) δ T,
    Likelihood.Guarantee hx (matrixEvent (h.pop 1 x) n B₁ B₂ D c)
      (graphSet (h.pop 1 x) n δ T B₁ B₂ D c ε) ε C p

theorem sharp_family [NeZero m] (e : Limits h δ T δ₀ B₀ B₁ B₂)
    (hB : 1 ≤ B) (hD : 0 < D) (hc : 0 < c) (hA : LargeA t m A)
    (he : 0 < ε) (he' : ε < 1) (hC : 0 < C) (hC' : C = Likelihood.sizeCost δ T B ε)
    (hb : 0 ≤ b) (ha : 32 ≤ a) (η : ℝ) :
    ∃ H R : ℝ, 0 < H ∧ 0 < R ∧ ∀ᶠ n in atTop, ∀ p, Probe.Side n p B →
      FixedSetup h m n p δ T B₁ B₂ D c ε B A C η t →
      ∀ᵐ x ∂uniform z r, ∀ᵐ y ∂uniform z r,
        Estimates (product (reference (graphContext P n) m n p)
          (full (graph h 1 n p δ T B₁ B₂ D c ε) m t 1 A (Paired.cutoff b (2*a))) x y)
          m n (last 1 n) (cubeGap P x y) (clock 1 n) (Paired.cutoff 0 a)
          (H / clock 1 n) R 0 := by
  have hm : 0 < m := NeZero.pos m
  let W := graphBound B δ T D
  have hW : B ≤ W := (graph_limits B δ T D).2.1
  have h₁ := hB.trans hW
  have h₂ : 0 < δ/4 := by have := e.pos; positivity
  have ht := rate_positive (zero_lt_one.trans_le h₁) h₂
  have hZ := gaussConst_pos hC ht
  have hS := shellConst_pos m hC ht
  have hR := (fineConst_bounds t m h₁ hC h₂ (show 0 ≤ volumeConst W A by
    have := hA.one; unfold volumeConst; positivity)).1
  have hE := (graph_error hD hc hC (by decide : 0 < 1)).1
  obtain ⟨K,hK,hk⟩ := paired_survival_clock hm h₁ hE (by norm_num : (0:ℝ) < (1/2)/8)
  have hs := separation_ready hD hc hC e.pos e.small e.big
  have hsz := Likelihood.eventually_size e.pos (zero_lt_one.trans_le e.big) hB
    (Likelihood.tolerance_pos δ T he) (Likelihood.radius_pos he he')
  have hcrit : Critical (fun _ => 1) 1 := critical_below tendsto_const_nhds
    (Eventually.of_forall fun _ => le_rfl)
  have hr := ready_event hA hcrit zero_lt_one le_rfl h₁ hC h₂ hE zero_lt_one
  refine ⟨combined m (gaussConst C (decayRate W (δ/4))) K b (shellConst m C (decayRate W (δ/4))),fineConst t m C (δ/4) (volumeConst W A)*exp b,
    ?_,mul_pos hR (exp_pos _),?_⟩
  · exact lt_max_of_lt_right (mul_pos hS (exp_pos _))
  filter_upwards [hk,hs,hsz,hr,time_ready m a,cutoff_ready (by linarith : 0 ≤ 2*a) hb]
    with n hpair hn hsz' hready htime hcut
  intro p hp hv
  have hg := (graph_error hD hc hC hp.hn).2
  have hreg := hready p (Replicate.Side.mono hp hW) _ hg
  filter_upwards [hv.1.family.estimate hcut,in_cube z r] with x hx hx'
  filter_upwards [hx,in_cube z r] with y hy hy'
  have hsp := cube_pair e hx' hy' hv.2 (hsz' p hp) hC' hn hg hreg hpair hb (by linarith : 0 ≤ 2*a)
  rw [fixed_surcharge] at hy
  exact refined hZ hK hS hR hb ha hv.1.size.horizon htime hsp hy

end GraphClustering.BoundaryRisk
end
