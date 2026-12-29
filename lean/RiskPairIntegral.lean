module

public import PairedSurvival
public import IntervalFamily

/-! Lift the conditional two-path survival estimate through the common Gaussian shift and the negative-angle integral. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.BoundaryRisk

variable {m n p j J d : ℕ}
variable {b a T A C c B R F H K V W D Δ ε η ξ r L u : ℝ}
variable {G X : Type} [MeasurableSpace G] [MeasurableSpace X] [Fintype G] [MeasurableSingletonClass G]
variable {μ : Measure G} [IsProbabilityMeasure μ]
variable {P Q : Model G X n p} {U V' : G → Probe.Op n}
variable {f g : X → Probe.Spike n p} {t : Probe.Design B H} {e E : ℝ}


def scalePrice (m j : ℕ) (Z K T b a : ℝ) :=
  ENNReal.ofReal ((Z / spacing (j+1))^m) * ENNReal.ofReal (Paired.price m j K T b a)

def Separated (x : ℝ≥0∞) (m J : ℕ) (Δ Z K T b a : ℝ) : Prop :=
  ∀ j < J, (j:ℝ) ≤ T ^ (1/8:ℝ) → spacing (j+1) < Δ → (1 ≤ j → Δ ≤ spacing j) →
    x ≤ scalePrice m j Z K T b a

theorem pair_integral [NeZero m] (s : Single μ P Q 1 Δ C c)
    (h₁ : Forms P Q U f B 1 Δ e) (h₂ : Forms Q P V' g B 1 Δ e)
    (hr : Regimes t m n p (boundaryHorizon T) 1 C c e R T W u)
    (hcomp : PairedEstimate m n B E η T K)
    (ht : ∀ j : ℕ, (j:ℝ) ≤ T ^ (1/8:ℝ) → spacing (j+1) < Δ → Paired.TraceGap P Q U V' j η)
    (he : Δ^2/2 + e ≤ 1) (he' : e ≤ E*Path.scale n) (hb : 0 ≤ b) (ha : 0 ≤ a) :
    Separated (I μ P Q
      (Replicate.restrict t R P U (boundaryHorizon T) (Paired.cutoff b a) (m := m))
      (Replicate.restrict t R Q V' (boundaryHorizon T) (Paired.cutoff b a)))
      m (boundaryHorizon T) Δ (gaussConst C (decayRate B c)) K T b a := by
  intro j hj hj' hd hu
  have hbar := hcomp h₁ h₂ hr.aspect (ht j hj' hd) he hu he' hj' hb ha t R
  have hc := hr.penalty
  exact negative s (good_restrict _ _ _ _ _ _) (good_restrict _ _ _ _ _ _) hbar
    hr.factor.le (rate_positive (zero_lt_one.trans_le hr.big) hc)
    (spacing_pos (j+1)) (spacing_le _) (rate_aspect hr.big hc hr.aspect)
    (hr.negative_shell hj hd.le)

end GraphClustering.BoundaryRisk
end
