module

public import PressureOriginalLoad
public import PressureOriginalMaxBase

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

/-- The population pressure in the original field coordinate.
The per-degree log expectation is written in factored form. -/
def fieldPressure (η : Param ℓ) (μ ν : ℕ → Measure ℝ) (ρ h b : ℝ) :=
  (∑' k, mass η k * ∫ z, log (site (ν k) k (tanh h) b z) + k*log (cosh h) ∂μ k) -
    mean η/2*log (1+(1+ρ⁻¹)*sinh h^2)

/-- Step 5 before maximizing in the field. The correction involving the
fourth power of b vanishes because the second loading moment is one. -/
theorem field_le_P [NeZero ℓ] (hd : 0 < δ) (hη : InBox δ T η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hm : Laws η e μ) (hn : Laws η e' ν) (hp : LoadingPair μ ν b γ)
    (H : Law (mass η) (crossR η e e') a) (ht : e.2.2 * e'.2.2 = ρ)
    (ha : a = mean η * ρ * endpointProduct η e e' ^ 2 / (1 - cg η * ρ))
    (hh : 0 ≤ h) (hb : 0 ≤ b) :
    Summable (fun k => mass η k * ∫ z, log (site (ν k) k (tanh h) b z) + k*log (cosh h) ∂μ k) ∧
    fieldPressure η μ ν ρ h b - rawProduct η e e' * b^2/2 ≤
      P (mass η) (crossR η e e') (mean η) ρ a h b := by
  have hq := ((q_sum hd hη he).sub (mass_hasSum hη)).mul_right γ
  rw [sub_self,zero_mul] at hq
  have hv := (vertexProduct_bounds hd hη he he').1.mul_right (b^2/2)
  have hs := (((H.tilt_summable hh hb).hasSum.add hv).sub hq)
  let f := fun k => mass η k * ∫ z, log (site (ν k) k (tanh h) b z) + k*log (cosh h) ∂μ k
  have hf (k : ℕ) : 0 ≤ f k :=
    mul_nonneg (H.nonneg k) (original_load hm hn hp hh hb k).1
  let g := fun k => mass η k * log (cosh (k*h) + b*crossR η e e' k*sinh (k*h)) +
    mass η k * (Degree.avg η e.1 k * Degree.avg η e'.1 k) * (b^2/2) -
    (mass η k * Degree.avg η e.1 k - mass η k)*γ
  have hfg (k : ℕ) : f k ≤ g k := by
    refine (mul_le_mul_of_nonneg_left (original_load hm hn hp hh hb k).2
      (H.nonneg k)).trans_eq ?_
    unfold g crossQ
    ring
  have hg : Summable g := hs.summable
  have hfs := Summable.of_nonneg_of_le hf hfg hg
  refine ⟨hfs,?_⟩
  have hsum := hasSum_le hfg hfs.hasSum hs
  simp only [sub_zero] at hsum
  rw [fieldPressure, P, rawProduct, ht, ← ha]
  unfold f at hsum
  linarith only [hsum]

end GraphClustering.Pressure.Original
end
