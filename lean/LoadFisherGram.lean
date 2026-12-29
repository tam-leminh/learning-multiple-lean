module

public import LoadMixturePositive
public import FisherSmooth

/-! Differentiating finite density mixtures and controlling their Hellinger distance. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open scoped ContDiff

variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [Fintype ι]
variable {ℓ n : ℕ} {a : ℝ → Cell ℓ} {r u L s t B : ℝ}

def densityMix (A : ι → Ω → ℝ) (a : ι → ℝ) (z : Ω) := ∑ i, a i * A i z

def pairing (μ : Measure Ω) (A : ι → Ω → ℝ) (i j : ι) :=
  ∫ z, A i z * A j z ∂μ

omit [MeasurableSpace Ω] in
theorem densityMix_nonneg {A : ι → Ω → ℝ} {a : ι → ℝ}
    (hA : ∀ i z, 0 ≤ A i z) (ha : ∀ i, 0 ≤ a i) (z : Ω) : 0 ≤ densityMix A a z :=
  sum_nonneg fun i _ => mul_nonneg (ha i) (hA i z)

theorem mix_measurable {A : ι → Ω → ℝ} (hA : ∀ i, Measurable (A i)) (a : ι → ℝ) :
    Measurable (densityMix A a) :=
  Finset.measurable_fun_sum univ fun i _ => measurable_const.mul (hA i)

theorem mix_integrable {A : ι → Ω → ℝ} (hA : ∀ i, Integrable (A i) μ) (a : ι → ℝ) :
    Integrable (densityMix A a) μ :=
  integrable_finsetSum univ fun i _ => (hA i).const_mul _

theorem mix_integral {A : ι → Ω → ℝ} (hA : ∀ i, Integrable (A i) μ) (a : ι → ℝ) :
    (∫ z, densityMix A a z ∂μ) = ∑ i, a i * ∫ z, A i z ∂μ := by
  unfold densityMix
  rw [integral_finsetSum _ (fun i _ => (hA i).const_mul (a i))]
  simp only [integral_const_mul]

theorem mix_pair {A : ι → Ω → ℝ}
    (hA : ∀ i j, Integrable (fun z => A i z * A j z) μ) (a b : ι → ℝ) :
    Integrable (fun z => densityMix A a z * densityMix A b z) μ ∧
      (∫ z, densityMix A a z * densityMix A b z ∂μ) = gram (pairing μ A) a b := by
  have he (z : Ω) : densityMix A a z * densityMix A b z =
      ∑ i, ∑ j, (a i*b j)*(A i z*A j z) := by
    rw [densityMix,densityMix,sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
  have hi (i : ι) (j : ι) := (hA i j).const_mul (a i*b j)
  simp_rw [he]
  refine ⟨integrable_finsetSum univ fun i _ => integrable_finsetSum univ fun j _ => hi i j,?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum univ fun j _ => hi i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [integral_const_mul,pairing]

def signed (A : Atoms n → Ω → ℝ) (r : Atoms n) := densityMix A (basis r)

omit [MeasurableSpace Ω] in
theorem signed_mix (A : Atoms n → Ω → ℝ) {v : Table n} (hv : ∀ i, ∑ j, v i j = 1) :
    densityMix (signed A) (coeffs v) = densityMix A (weights v) :=
  funext fun z => (sum_change hv fun b => A b z).symm

structure GramControl (μ : Measure Ω) (A : Atoms n → Ω → ℝ) (u B : ℝ) : Prop where
  nonneg : ∀ i z, 0 ≤ A i z
  meas : ∀ i, Measurable (A i)
  integrable : ∀ i j, Integrable (fun z => A i z * A j z) μ
  pos : ∀ i j, 0 ≤ gram (pairing μ A) (basis i) (basis j)
  bound : gram (pairing μ A) (weights (fun _ => inflated u)) (weights (fun _ => inflated u)) ≤ B

variable {A : Atoms n → Ω → ℝ}

theorem GramControl.dominated (h : GramControl μ A u B)
    {v : Atoms n → ℝ} {D : ℝ}
    (hv : ∀ i, |v i| ≤ coeffs (fun _ => inflated u) i * D) :
    Integrable (fun z => (densityMix (signed A) v z)^2) μ ∧
      (∫ z, (densityMix (signed A) v z)^2 ∂μ) ≤ B * D^2 := by
  let w := coeffs (n := n) (fun _ => inflated u)
  let K := pairing μ (signed A)
  have hi (i j : Atoms n) : Integrable (fun z => signed A i z * signed A j z) μ :=
    (mix_pair h.integrable _ _).1
  have hp (i j : Atoms n) : 0 ≤ K i j := by
    change 0 ≤ ∫ z, densityMix A (basis i) z * densityMix A (basis j) z ∂μ
    rw [(mix_pair h.integrable _ _).2]
    exact h.pos i j
  have hw : gram K w w ≤ B := by
    unfold K w
    rw [← (mix_pair hi _ _).2,signed_mix A (fun _ => inflated_sum u),
      (mix_pair h.integrable _ _).2]
    exact h.bound
  simp only [sq]
  refine ⟨(mix_pair hi _ _).1,?_⟩
  rw [(mix_pair hi _ _).2,← sq D]
  apply le_trans _ (mul_le_mul_of_nonneg_right hw (sq_nonneg D))
  unfold gram
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have he : v i * v j ≤ w i * D * (w j * D) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (hv i) (hv j) (abs_nonneg _) ((abs_nonneg _).trans (hv i))
  exact (mul_le_mul_of_nonneg_right he (hp i j)).trans_eq (by unfold K; ring)

private def smoothMix (A : Atoms n → Ω → ℝ) (a : ℝ → Cell ℓ) (x : Types ℓ n)
    (s : ℝ) := densityMix (signed A) (coeffs (array (a s) x))

omit [MeasurableSpace Ω] in
private theorem smoothMix_deriv (h : Cells r u a) (x : Types ℓ n)
    (k : ℕ) (ht : t ∈ Set.Icc (-2*r) (2*r)) :
    (fun z => iteratedDeriv k (fun y => smoothMix A a x y z) t) =
      densityMix (signed A) (fun i => iteratedDeriv k (fun y => coeffs (array (a y) x) i) t) := by
  funext z
  have hd (i : Atoms n) (_ : i ∈ univ) :
      ContDiffAt ℝ k (fun y => coeffs (array (a y) x) i * signed A i z) t :=
    ((h.smooth_coeffs ht x i).mul contDiffAt_const).of_le (by simp)
  unfold smoothMix densityMix
  rw [iteratedDeriv_fun_sum hd]
  simp only [iteratedDeriv_mul_const_field]

theorem GramControl.hellinger [IsProbabilityMeasure μ] (h : GramControl μ A u B) (hB : 0 < B)
    (ha : Cells r u a) (hu : 1/3 ≤ u) (hu' : u ≤ 1/2)
    (hL : 1 ≤ L) (hS : Scaled a r u L) (x : Types ℓ n)
    (hs : s ∈ Set.Icc (-r) r) (ht : t ∈ Set.Icc (-r) r) :
    (∫ z, (√(densityMix A (weights (array (a s) x)) z) - √(densityMix A (weights (array (a t) x)) z))^2 ∂μ) ≤
      fisherConst r (B * (L^3)^2) * (s-t)^2 := by
  have he (v : ℝ) (hv : v ∈ Set.Icc (-2*r) (2*r)) :
      smoothMix A a x v = densityMix A (weights (array (a v) x)) :=
    signed_mix A (fun i => ha.total v hv (x i))
  rw [← he s (Fisher.inside ha.radius hs),← he t (Fisher.inside ha.radius ht)]
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine sqrt_lipschitz ha.radius (by positivity) (smoothMix A a x) ?_ ?_ ?_ ?_ hs ht
  · intro v hv
    rw [he v hv]
    exact densityMix_nonneg h.nonneg (weights_nonneg (fun i j => (ha.pos v hv (x i) j).le))
  · intro z v hv
    exact ContDiffAt.sum fun i _ => (ha.smooth_coeffs hv x i).mul contDiffAt_const
  · intro k _ v hv
    rw [smoothMix_deriv ha x k hv]
    exact mix_measurable (fun i => mix_measurable h.meas (basis i)) _
  · intro k hk v hv
    have hh := h.dominated (fun i => ha.deriv_bound hu hu' hL hS hv x i k hk)
    rw [← smoothMix_deriv ha x k hv] at hh
    exact hh

end GraphClustering.LoadingPath
end

