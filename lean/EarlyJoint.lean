module

public import EarlyMixed
public import EarlyMass
public import EarlyRegion

/-! Uniform early-event success and a separate lower bound for the mass of the same event. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cube GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology NNReal ENNReal ContDiff RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c ξ b η α L : ℝ}
variable {h : Region P a u U z r K} {m n p k : ℕ} {levels : ℕ → ℝ}
variable [NeZero ℓ] {w : ℝ}


/-- The unconditional draw and the statistic with the fixed walk cutoff.
Only the auxiliary truncation fields use the empty choices. -/
def actual (h : Region P a u U z r K) (l : ℝ) (n p : ℕ) (B₂ : ℝ) :=
  graph h l n p 0 0 0 B₂ 0 0 0

def earlySuccess (h : Region P a u U z r K) (m n p : ℕ) (B₂ l α w : ℝ) :=
  let E := actual h l n p B₂
  maxSuccess (uniform z r) E (fun x => (h.pop l x).covariance) (exp (-α*clock l n))
    (fun x => win (E x) m l α w)

theorem early_eq (h : Region P a u U z r K) (m n p : ℕ) (B₂ l α w δ T B₁ D c η : ℝ) :
    earlySuccess h m n p B₂ l α w =
      let E := graph h l n p δ T B₁ B₂ D c η
      maxSuccess (uniform z r) E Interval.coord (exp (-α*clock l n))
        (fun x => win (E x) m l α w) := by
  unfold earlySuccess maxSuccess
  refine iSup_congr fun f => lintegral_congr_ae ?_
  filter_upwards [in_cube z r] with x hx
  rw [h.target hx]
  rfl

theorem critical_below (hl : Tendsto levels atTop (𝓝 1))
    (hu : ∀ᶠ n in atTop, levels n ≤ 1) : Critical levels 1 := by
  refine ⟨hl,?_⟩
  filter_upwards [hu,log_inf.eventually (eventually_ge_atTop 0)] with n hn hs
  simp [max_eq_right (sub_nonpos.mpr hn),hs]

omit [NeZero ℓ] in
theorem nonzero (hij : i < j) (hm : m = 2*dimension ℓ g) : 0 < m := by
  have h : i.val < j.val := hij
  unfold dimension at hm
  omega

end GraphClustering.Early
end
