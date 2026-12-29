module

public import LocalProfile
public import LocalSeries

/-! A single finite support approximating both boundary means without
increasing the limiting sum of squared weights under either law. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

open Filter Finset GraphClustering.Degree

namespace GraphClustering.LocalLaw

variable {ℓ : ℕ} {δ R τ B ν ν' ε : ℝ} {η : Param ℓ} {e f : Triple ℓ}

def atomMean (η : Param ℓ) (e : Triple ℓ) (ν : ℝ) (s : Finset Atom) (w : Atom → ℝ) : ℝ :=
  ν * ∑ a ∈ s, w a * atomSignal η e a

def atomSquare (η : Param ℓ) (τ : ℝ) (s : Finset Atom) (w : Atom → ℝ) : ℝ :=
  ∑ a ∈ s, w a ^ 2 * atomMass η τ a

variable [NeZero ℓ]

private theorem mean_tendsto (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible η τ B e) (hν : ν * rawNorm η e = 1)
    {w : Atom → ℝ} {r : ℝ} (hs : HasSum (fun a => atomMass η 0 a * weight η e a * w a) r) :
    Tendsto (fun s => atomMean η e ν s w) atTop (nhds r) := by
  have hν' : ν = 1 / rawNorm η e := (eq_div_iff (rawNorm_pos hδ hη hτ hB he).ne').mpr hν
  have h : HasSum (fun a => ν * (w a * atomSignal η e a)) r := by
    refine hs.congr_fun fun a => ?_
    rw [atomSignal_eq hδ hη, hν', weight]
    ring
  simp only [atomMean, mul_sum]
  exact h

private theorem square_le_one (hδ : 0 < δ) (hη : InBox δ R η) {t : ℝ}
    (hs : HasSum (fun a => atomMass η t a * weight η e a ^ 2) 1) (s : Finset Atom) :
    atomSquare η t s (weight η e) ≤ 1 := by
  have h := hs.summable.sum_le_tsum s (fun a _ =>
    mul_nonneg (atomMass_pos hδ hη t a).le (sq_nonneg _))
  rw [hs.tsum_eq] at h
  simpa only [atomSquare, mul_comm (weight η e _ ^ 2)] using h

/-- One set of atoms and the first law's weights work under both laws.
The sum of squared weights is bounded for every finite support. -/
theorem select_atoms (hδ : 0 < δ) (hη : InBox δ R η) (hτ : τ < 1) (hB : B < 1)
    (he : Admissible η τ B e) (hf : Admissible η τ B f)
    (hν : ν * rawNorm η e = 1) (hν' : ν' * rawNorm η f = 1) (hε : 0 < ε) :
    ∃ s : Finset Atom, let w := weight η e
      |atomMean η e ν s w - 1| < ε ∧
      |atomMean η f ν' s w - (∑' i, profile η f i * profile η e i)| < ε ∧
      atomSquare η e.2.2 s w ≤ 1 ∧ atomSquare η f.2.2 s w ≤ 1 := by
  have hs := atomSquare_hasSum hδ hη hτ hB he 0
  have hfirst := mean_tendsto hδ hη hτ hB he hν (w := weight η e)
    (hs.congr_fun fun _ => by ring)
  have hsecond := mean_tendsto hδ hη hτ hB hf hν' (w := weight η e)
    (atomProduct_hasSum hδ hη hB hf he 0)
  obtain ⟨s, h₁, h₂⟩ := ((Metric.tendsto_nhds.mp hfirst ε hε).and
    (Metric.tendsto_nhds.mp hsecond ε hε)).exists
  rw [Real.dist_eq] at h₁ h₂
  exact ⟨s, h₁, h₂, square_le_one hδ hη (atomSquare_hasSum hδ hη hτ hB he _) s,
    square_le_one hδ hη (atomSquare_hasSum hδ hη hτ hB he _) s⟩

end GraphClustering.LocalLaw
end
