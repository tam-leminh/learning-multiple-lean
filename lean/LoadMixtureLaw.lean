module

public import LoadFisherMass

/-! Recover the finite three-atom loading and sign law from the original sample. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular PairTest

variable {ℓ n p : ℕ} {P Q : Population ℓ} {K : ℝ} {a : Cell ℓ}

theorem loading_eq (h : Realizes P Q a) (ha : ∀ i j, 0 ≤ a i j)
    (x : Types ℓ n) (z : Spins n) :
    loadingLaw Q.b (labels x z) =
      ∑ b : Atoms n, ENNReal.ofReal (weights (array a x) b) • Measure.dirac (atomValues b) := by
  unfold loadingLaw
  refine Measure.pi_eq fun s hs => ?_
  simp only [sum_apply,smul_apply,smul_eq_mul,labels,h.atoms]
  rw [Fintype.prod_sum (κ := fun _ => Fin 3)
    (fun i j => ENNReal.ofReal (a (x i) j) * Measure.dirac (j.val:ℝ) (s i))]
  refine sum_congr rfl fun b _ => ?_
  simp only [prod_mul_distrib,weights,array]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ha (x i) (b i))]
  congr 1
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  by_cases hv : atomValues b ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem hv]
    refine Eq.symm (prod_eq_one fun i _ => ?_)
    rw [Measure.dirac_apply' _ (hs i),Set.indicator_of_mem (show ((b i).val:ℝ) ∈ s i from
      hv i (Set.mem_univ i))]
    rfl
  rw [Set.indicator_of_notMem hv]
  have hf : ¬ ∀ i, atomValues b i ∈ s i := fun he => hv (fun i _ => he i)
  obtain ⟨i,hi⟩ := not_forall.mp hf
  exact Eq.symm (prod_eq_zero (mem_univ i) (by
    rw [Measure.dirac_apply' _ (hs i),Set.indicator_of_notMem (show ((b i).val:ℝ) ∉ s i from hi)]))

theorem loading_int (h : Realizes P Q a) (ha : ∀ i j, 0 ≤ a i j)
    (x : Types ℓ n) (z : Spins n) {f : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, f y ∂loadingLaw Q.b (labels x z)) =
      ∑ b, ENNReal.ofReal (weights (array a x) b) * f (atomValues b) := by
  rw [loading_eq h ha x z,lintegral_finsetSum_measure]
  exact sum_congr rfl fun b _ => by rw [lintegral_smul_measure,smul_eq_mul,lintegral_dirac' _ hf]

theorem labels_sum {M : Type} [AddCommMonoid M] (F : (Fin n → Label ℓ) → M) :
    ∑ y, F y = ∑ x : Types ℓ n, ∑ z : Spins n, F (labels x z) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin ℓ) (fun _ => Bool)
  rw [← Fintype.sum_prod_type' (fun x z => F (labels x z))]
  exact (e.symm.sum_comp F).symm

theorem joint_sum [NeZero ℓ] (h : Sparse P n K) (x : Types ℓ n) (z : Spins n)
    (g : Graph n) :
    ∑ y, ENNReal.ofReal (Path.jointMass P.η P.τ (labels x z) g y) =
      ENNReal.ofReal (prior P x * fair n * (mass P x g * ratio P x z g)) := by
  obtain ⟨_,_,hd,hP,_⟩ := P.common_box P
  have hl : ∏ i, labelWeight P.η (labels x z i) = prior P x * fair n := by
    simp only [labelWeight,Population.η,labels,prior,fair,div_eq_mul_inv,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,one_mul]
  simp only [Path.jointMass,hl,← h.mass_ratio]
  rw [← ENNReal.ofReal_sum_of_nonneg,← mul_sum,
    product_total (w := fun i => posterior P.η (degree g i)) (fun i => posterior_sum hd hP _),mul_one]
  intro y _
  exact mul_nonneg (mul_nonneg (mul_nonneg (prior_pos _ _) (fair_pos _).le)
    (mul_nonneg (h.mass_nonneg _ _) (h.ratio_nonneg _ _ _)))
    (prod_nonneg fun _ _ => (posterior_pos hd hP _ _).le)

def atomMass (P : Population ℓ) (a : Cell ℓ) (x : Types ℓ n) (z : Spins n)
    (g : Graph n) (b : Atoms n) :=
  prior P x * fair n * (mass P x g * ratio P x z g) * weights (array a x) b

theorem atomMass_nonneg (h : Sparse P n K) (ha : ∀ i j, 0 ≤ a i j)
    (x : Types ℓ n) (z : Spins n) (g : Graph n) (b : Atoms n) :
    0 ≤ atomMass P a x z g b :=
  mul_nonneg (mul_nonneg (mul_nonneg (prior_pos _ _) (fair_pos _).le)
    (mul_nonneg (h.mass_nonneg x g) (h.ratio_nonneg x z g)))
    (weights_nonneg (fun i => ha (x i)) b)

theorem vertex_lint [NeZero ℓ] (h : Sparse P n K) (hr : Realizes P Q a)
    (ha : ∀ i j, 0 ≤ a i j) {f : Vertex n ℓ → ℝ≥0∞} (hf : Measurable f)
    (he : ∀ y g q b, f ((y,g,q),b) = f ((y,g,0),b)) :
    (∫⁻ y, f y ∂Empirical.law Q n) =
      ∑ x, ∑ z, ∑ g, ∑ b, ENNReal.ofReal (atomMass P a x z g b) *
        f ((labels x z,g,0),atomValues b) := by
  simp only [Empirical.law,vertexLaw,hr.eta,hr.tau,
    lintegral_finsetSum_measure,lintegral_smul_measure,smul_eq_mul]
  rw [labels_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun z _ => sum_congr rfl fun g _ => ?_
  have hi (q : Types ℓ n) :
      (∫⁻ y, f y ∂(loadingLaw Q.b (labels x z)).map (fun y => ((labels x z,g,q),y))) =
        ∑ b, ENNReal.ofReal (weights (array a x) b) * f ((labels x z,g,0),atomValues b) := by
    rw [lintegral_map hf (show Measurable (fun y : Fin n → ℝ => ((labels x z,g,q),y)) from
      measurable_const.prodMk measurable_id)]
    rw [loading_int hr ha x z (f := fun y => f ((labels x z,g,q),y))
      (hf.comp (measurable_const.prodMk measurable_id))]
    exact sum_congr rfl fun b _ => by rw [he]
  simp_rw [hi]
  rw [← sum_mul,joint_sum h,mul_sum]
  have hp := mul_nonneg (mul_nonneg (prior_pos P x) (fair_pos n).le)
    (mul_nonneg (h.mass_nonneg x g) (h.ratio_nonneg x z g))
  exact sum_congr rfl fun b _ => by rw [atomMass,ENNReal.ofReal_mul hp,← mul_assoc]


end GraphClustering.LoadingPath
end

