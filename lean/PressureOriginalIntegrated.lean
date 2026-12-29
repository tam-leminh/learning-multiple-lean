module

public import PressureOriginalIntegratedBase
public import PressureOriginalFTCLog

/-! The common threshold event gives the pressure estimate simultaneously
for every real field, loading coefficient and admissible second law. -/

@[expose] public section
noncomputable section
open Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
namespace GraphClustering.Pressure.Original

variable {n ℓ : ℕ} [NeZero ℓ] {P : Population ℓ} {w : Vertex n ℓ}
variable {e' : Triple ℓ} {ν : ℕ → Measure ℝ} {ρ δ K : ℝ}

theorem Emp.size_error (he : Emp P w (K/√n)) (hv : ∀ i, w.2 i ∈ Set.Icc (0:ℝ) 2)
    (hn : 0 < n) :
    |(size (Empirical.deg w):ℝ) - n * mean P.η| ≤ K * √n := by
  have hm : (0:ℝ) < n := by positivity
  have hu := mul_le_mul_of_nonneg_left (he.degree_error hv) hm.le
  rw [← abs_of_pos hm] at hu
  rw [← abs_mul,abs_of_pos hm,mul_sub,← mul_assoc,mul_inv_cancel₀ hm.ne',one_mul,
    show (n:ℝ) * (K/√n) = K*√n by
      have : 0 < √(n:ℝ) := by positivity
      field_simp
      rw [Real.sq_sqrt hm.le]
      ring] at hu
  rw [size_cast,P.mean_eq]
  exact hu

/-- Empirical form of Step 4 with no restrictions on the magnitudes of h and b. -/
theorem Emp.integrated_le_F (he : Emp P w (K/√n)) (hv : ∀ i, w.2 i ∈ Set.Icc (0:ℝ) 2)
    (hν : Laws P.η e' ν) (hδ : 0 < δ) (hρ : δ ≤ ρ) (hK : 0 ≤ K)
    (hn : 0 < n) (h b : ℝ) :
    integrated ν (Empirical.deg w) (root w.2) ρ b (tanh h) ≤
      exp (n*F P.η (given P) ν ρ |h| |b| + fieldCost δ K*√n*(h^2+b^2)) :=
  Original.integrated_le_F hν (fun i => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (hv i).2⟩)
    hδ hρ hK hn (he.size_error hv hn) (he.logCosh_error hv hν.prob hν.bounds |h| |b|).2

end GraphClustering.Pressure.Original
end
