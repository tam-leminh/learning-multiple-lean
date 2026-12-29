module

public import LoadFisherLocal

/-! Uniform one-network Hellinger bound for the observed graph and features. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular

variable {ℓ n p : ℕ} {P : Population ℓ} {K r u δ C L D b s t : ℝ} {a : ℝ → Cell ℓ}

theorem obsDensity_gap (h : Sparse P n K) {v w : Cell ℓ} (hv : ∀ i j, 0 ≤ v i j)
    (hw : ∀ i j, 0 ≤ w i j) (p : ℕ) :
    (∫ o, gap (obsDensity P v o) (obsDensity P w o) ∂reference (n := n) 1 p) ≤
      ∑ x : Types ℓ n, prior P x *
        ∫ o, localGap P v w x (stdGaussian (E p)) o ∂reference (mass P x) p := by
  let f (x : Types ℓ n) (o : Obs n p) :=
    mass P x o.1 * localGap P v w x (stdGaussian (E p)) o
  have hi (x : Types ℓ n) := reference_weight (h.mass_nonneg x)
    (localGap_meas P v w x (stdGaussian (E p))) (localGap_slice h hv hw x _)
  have hfi (x : Types ℓ n) : Integrable (f x) (reference 1 p) := (hi x).1
  calc
    _ ≤ ∫ o, densityMix f (prior P) o ∂reference 1 p := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => gap_pos _ _)
        (mix_integrable hfi _) (Eventually.of_forall fun o => ?_)
      unfold obsDensity densityMix f localGap
      simp_rw [← mul_assoc]
      exact gap_mix (fun x => mul_nonneg (prior_pos _ _) (h.mass_nonneg x o.1))
        (fun x => localDensity_nonneg h hv x _ _) (fun x => localDensity_nonneg h hw x _ _)
    _ = _ := by
      rw [mix_integral hfi]
      exact sum_congr rfl fun x _ => congrArg (prior P x * ·) (hi x).2

structure Regular (a : ℝ → Cell ℓ) (r u L D : ℝ) : Prop where
  cells : Cells r u a
  large : 1 ≤ L
  scale : Scaled a r u L
  positive : 0 < D
  lipschitz : ∀ i j, ∀ s ∈ Set.Icc (-2*r) (2*r), ∀ t ∈ Set.Icc (-2*r) (2*r),
    |√(a s i j) - √(a t i j)| ≤ D*|s-t|

theorem Cells.regular (h : Cells r u a) : ∃ L D, Regular a r u L D := by
  obtain ⟨L,hL,hS⟩ := h.scaled
  obtain ⟨D,hD,hD'⟩ := h.root_lip
  exact ⟨L,D,h,hL,hS,hD,hD'⟩

theorem Regular.nonneg (ha : Regular a r u L D) (hs : s ∈ Set.Icc (-r) r) :
    ∀ i j, 0 ≤ a s i j :=
  fun i j => (ha.cells.pos _ (Fisher.inside ha.cells.radius hs) i j).le

theorem Regular.conditional (ha : Regular a r u L D) (hI : Inflation P u δ C)
    (h : Sparse P n K) (hp : 0 < p) (x : Types ℓ n)
    (hs : s ∈ Set.Icc (-r) r) (ht : t ∈ Set.Icc (-r) r) :
    (∫ o, localGap P (a s) (a t) x (stdGaussian (E p)) o ∂reference (mass P x) p) ≤
      (fisherConst r (graphCost K * C * (L^3)^2) + excessMass P δ x p * (3*D^2)) * (s-t)^2 := by
  have := h.reference_prob x p
  let S := retain P δ x p
  have hi := hI.control h hp x
  have hu := ha.nonneg hs
  have hv := ha.nonneg ht
  have hs' := Fisher.inside ha.cells.radius hs
  have ht' := Fisher.inside ha.cells.radius ht
  have h₁ := hi.hellinger (mul_pos (graphCost_pos _) hI.pos) ha.cells hI.low.le hI.high.le
    ha.large ha.scale x hs ht
  have h₂ := gap_weight_bound hu hv (ha.cells.total s hs') (ha.cells.total t ht')
    (fun i j => ha.lipschitz i j s hs' t ht') x
  apply (localGap_split h hu hv x S (compact_retain _ _ _ _).measurableSet).trans
  rw [add_mul]
  refine add_le_add h₁ ((localGap_contraction h hu hv x _).trans ?_)
  refine (mul_le_mul_of_nonneg_right h₂ measureReal_nonneg).trans_eq ?_
  unfold excessMass
  ring

def hellingerConst (P : Population ℓ) (r K C L D b δ : ℝ) :=
  fisherConst r (graphCost K * C * (L^3)^2) + avgCost P b δ * (3*D^2)

theorem Regular.constant_pos (ha : Regular a r u L D) (hI : Inflation P u δ C)
    (hb : 1 ≤ b) (K : ℝ) : 0 < hellingerConst P r K C L D b δ := by
  have hL : 0 < L := zero_lt_one.trans_le ha.large
  exact add_pos_of_pos_of_nonneg
    (fisherConst_pos ha.cells.radius (mul_pos (mul_pos (graphCost_pos K) hI.pos)
      (by positivity))) (mul_nonneg (avgCost_nonneg P hb _) (by positivity))

theorem Regular.hellinger (ha : Regular a r u L D) (hI : Inflation P u δ C)
    (h : Sparse P n K) (hb : 1 ≤ b) (hside : Side n p b)
    (hs : s ∈ Set.Icc (-r) r) (ht : t ∈ Set.Icc (-r) r) :
    (∫ o, gap (obsDensity P (a s) o) (obsDensity P (a t) o) ∂reference (n := n) 1 p) ≤
      hellingerConst P r K C L D b δ * (s-t)^2 := by
  apply (obsDensity_gap h (ha.nonneg hs) (ha.nonneg ht) p).trans
  refine (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (ha.conditional hI h hside.hp x hs ht) (prior_pos _ _)).trans ?_
  simp only [← mul_assoc,mul_add,sum_add_distrib,← sum_mul,prior_sum,one_mul]
  simp only [hellingerConst,add_mul,← mul_assoc]
  have he := excessMass_avg P hI.tolerance hb hside
  exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (by norm_num : (0:ℝ) ≤ 3)) (sq_nonneg _)) (sq_nonneg _)) _

end GraphClustering.LoadingPath
end

