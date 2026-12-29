module

public import PressureOriginalField
public import PressureOriginalMax

/-! Original angular argument, Steps 4 and 5. Integrate the two loading
laws at fixed degree before taking the mixed Poisson average. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree
open scoped Topology Classical
namespace GraphClustering.Pressure.Original

variable {k : ℕ} {h b ρ γ : ℝ} {ℓ : ℕ}
  {η : Param ℓ} {e e' : Triple ℓ} {μ ν : ℕ → Measure ℝ}

variable {δ T τ B a : ℝ}

def F (η : Param ℓ) (μ ν : ℕ → Measure ℝ) (ρ h b : ℝ) :=
  (∑' k, mass η k * ∫ z, logCosh (ν k) k h b z ∂μ k) -
    mean η/2*log (1+(1+ρ⁻¹)*sinh h^2)

theorem field_eq (hn : Laws η e' ν) (μ : ℕ → Measure ℝ) (ρ h b : ℝ) :
    F η μ ν ρ h b = fieldPressure η μ ν ρ h b := by
  unfold F fieldPressure
  congr 1
  apply tsum_congr
  intro k
  have := hn.prob k
  rw [show logCosh (ν k) k h b = fun z =>
    log (site (ν k) k (tanh h) b z) + k*log (cosh h) from
      funext (logCosh_site (hn.bounds k) k h b)]

end GraphClustering.Pressure.Original
end
