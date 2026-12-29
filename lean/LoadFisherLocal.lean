module

public import LoadMixtureDensity

/-! Hellinger contraction under marginalization of the exceptional component. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular

variable {ℓ n p : ℕ} {P : Population ℓ} {K : ℝ} {a c : Cell ℓ}
variable {ρ : Measure (E p)} [IsFiniteMeasure ρ]

theorem localDensity_slice (P : Population ℓ) (a : Cell ℓ) (x : Types ℓ n)
    (ρ : Measure (E p)) [IsFiniteMeasure ρ] (g : Graph n) :
    Integrable (fun y => localDensity P a x ρ (g,y)) (stdGaussian (Data n p)) := by
  exact mix_integrable (A := fun b y => block P x ρ b (g,y))
    (fun b => block_slice P x ρ b g) (weights (array a x))

theorem localDensity_add (P : Population ℓ) (a : Cell ℓ) (x : Types ℓ n)
    (ρ σ : Measure (E p)) [IsFiniteMeasure ρ] [IsFiniteMeasure σ] (o : Obs n p) :
    localDensity P a x (ρ+σ) o = localDensity P a x ρ o + localDensity P a x σ o := by
  simp only [localDensity,densityMix,block_add,mul_add,sum_add_distrib]

def localGap (P : Population ℓ) (a c : Cell ℓ) (x : Types ℓ n) (ρ : Measure (E p))
    (o : Obs n p) := gap (localDensity P a x ρ o) (localDensity P c x ρ o)

theorem localGap_pos (P : Population ℓ) (a c : Cell ℓ) (x : Types ℓ n) (ρ : Measure (E p))
    (o : Obs n p) : 0 ≤ localGap P a c x ρ o := gap_pos _ _

theorem localGap_meas (P : Population ℓ) (a c : Cell ℓ) (x : Types ℓ n)
    (ρ : Measure (E p)) [IsFiniteMeasure ρ] : Measurable (localGap P a c x ρ) :=
  ((localDensity_meas P a x ρ).sqrt.sub (localDensity_meas P c x ρ).sqrt).pow_const 2

theorem localGap_slice (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j) (hc : ∀ i j, 0 ≤ c i j)
    (x : Types ℓ n) (ρ : Measure (E p)) [IsFiniteMeasure ρ] (g : Graph n) :
    Integrable (fun y => localGap P a c x ρ (g,y)) (stdGaussian (Data n p)) :=
  gap_integrable (localDensity_slice _ _ _ _ _) (localDensity_slice _ _ _ _ _)
    (fun y => localDensity_nonneg h ha x ρ (g,y)) (fun y => localDensity_nonneg h hc x ρ (g,y))

theorem localGap_int (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j) (hc : ∀ i j, 0 ≤ c i j)
    (x : Types ℓ n) (ρ : Measure (E p)) [IsFiniteMeasure ρ] :
    Integrable (localGap P a c x ρ) (reference (mass P x) p) :=
  (reference_integral (h.mass_nonneg x) (localGap_meas _ _ _ _ _) (localGap_slice h ha hc x ρ)).1

theorem localGap_contraction (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j)
    (hc : ∀ i j, 0 ≤ c i j) (x : Types ℓ n) (ρ : Measure (E p)) [IsFiniteMeasure ρ] :
    (∫ o, localGap P a c x ρ o ∂reference (mass P x) p) ≤
      (∑ b, gap (weights (array a x) b) (weights (array c x) b)) * ρ.real Set.univ := by
  let d := fun b => gap (weights (array a x) b) (weights (array c x) b)
  have hi (b : Atoms n) : Integrable (block P x ρ b) (reference (mass P x) p) :=
    (reference_integral (h.mass_nonneg x) (block_meas P x ρ b) (block_slice P x ρ b)).1
  calc
    _ ≤ ∫ o, densityMix (block P x ρ) d o ∂reference (mass P x) p := by
      refine integral_mono (localGap_int h ha hc x ρ) (mix_integrable hi d) fun o => ?_
      have hd := gap_mix (w := fun b => block P x ρ b o) (x := weights (array a x))
        (y := weights (array c x)) (fun b => block_nonneg h x ρ b o)
        (weights_nonneg fun i => ha (x i)) (weights_nonneg fun i => hc (x i))
      simp only [localGap,localDensity,densityMix,d,mul_comm] at hd ⊢
      exact hd
    _ = _ := by
      rw [mix_integral hi d]
      simp only [block_integral h,d,sum_mul]

theorem localGap_split (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j)
    (hc : ∀ i j, 0 ≤ c i j) (x : Types ℓ n) (S : Set (E p)) (hS : MeasurableSet S) :
    (∫ o, localGap P a c x (stdGaussian (E p)) o ∂reference (mass P x) p) ≤
      (∫ o, localGap P a c x (trim S) o ∂reference (mass P x) p) +
        ∫ o, localGap P a c x (trim Sᶜ) o ∂reference (mass P x) p := by
  have he : stdGaussian (E p) = trim S + trim Sᶜ :=
    (Measure.restrict_add_restrict_compl hS).symm
  rw [he,← integral_add (localGap_int h ha hc x (trim S)) (localGap_int h ha hc x (trim Sᶜ))]
  refine integral_mono (localGap_int h ha hc x _) ((localGap_int h ha hc x _).add
    (localGap_int h ha hc x _)) fun o => ?_
  simp only [localGap,localDensity_add]
  exact gap_add (localDensity_nonneg h ha _ _ _) (localDensity_nonneg h hc _ _ _)
    (localDensity_nonneg h ha _ _ _) (localDensity_nonneg h hc _ _ _)

end GraphClustering.LoadingPath
end
