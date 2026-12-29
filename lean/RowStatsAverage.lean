module

public import RowStatsRatio

/-! The reciprocal replication bound on the actual iid law, uniformly in the number of networks. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Cycle GraphClustering.LoadingPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.RowStats

variable {ℓ n p m : ℕ} {P : Population ℓ} {F : Classes ℓ}
variable {δ R b l u v a c M K t : ℝ} {η : Param ℓ} {g : Cube.Given}
variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {ν : Measure X}
variable {f : Ω → ℝ}
variable [IsProbabilityMeasure μ] {A D θ : ℝ}


def sample (f : Ω → ℝ) (x : Fin m → Ω) := (m:ℝ)⁻¹ * ∑ i, f (x i)

theorem sample_meas (hf : Measurable f) : Measurable (sample (m := m) f) := by
  unfold sample
  fun_prop

theorem Bound.sample_moment (h : Bound μ f u v) (hm : 0 < m) :
    Integrable (fun x => (sample f x - u)^2) (iid m μ) ∧
      (∫ x, (sample f x - u)^2 ∂iid m μ) ≤ v/m := by
  let X := fun x : Fin m → Ω => ∑ i, f (x i)
  let W := fun _ : Fin m => μ
  have hi (i : Fin m) : MemLp (fun x => f (x i)) 2 (iid m μ) :=
    h.lp.comp_measurePreserving (measurePreserving_eval W i)
  have hs : MemLp X 2 (iid m μ) := memLp_finsetSum _ fun i _ => hi i
  have hl : MemLp (sample f) 2 (iid m μ) := hs.const_mul _
  have hm' : (m:ℝ) ≠ 0 := by positivity
  have he : (∫ x, sample f x ∂iid m μ) = u := by
    unfold sample
    rw [integral_const_mul,integral_finsetSum _ fun i _ => (hi i).integrable (by norm_num)]
    have hv (i : Fin m) : (∫ x, f (x i) ∂iid m μ) = u :=
      (integral_comp_eval (μ := W) (i := i) h.lp.aestronglyMeasurable).trans h.avg
    simp only [hv,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,inv_mul_cancel_left₀ hm']
  refine ⟨(hl.sub (memLp_const u)).integrable_sq,?_⟩
  have hv : variance X (iid m μ) = m * variance f μ := by
    have hh := variance_sum_pi (μ := W) (X := fun _ => f) (fun _ => h.lp)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,W] at hh
    convert hh using 2
    ext
    simp only [X,Finset.sum_apply]
  have hle : variance f μ ≤ v := by
    rw [variance_eq_sub h.lp]
    exact (sub_le_self _ (sq_nonneg _)).trans h.moment
  have hd := variance_eq_integral hl.aemeasurable
  rw [he] at hd
  rw [← hd]
  unfold sample
  rw [variance_const_mul,hv]
  exact (show ((m:ℝ)⁻¹)^2 * (m * variance f μ) = variance f μ / m by field_simp).trans_le
    (div_le_div_of_nonneg_right hle (by positivity))

def output (a M : ℝ) (f g k : Ω → ℝ) (x : Fin m → Ω) :=
  report a M (sample f x) (sample g x) (sample k x)

theorem measurable_output (a M : ℝ) {g k : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hk : Measurable k) :
    Measurable (output (m := m) a M f g k) := by
  have hx := sample_meas (m := m) hf
  have hy := sample_meas (m := m) hg
  have hz := sample_meas (m := m) hk
  unfold output report restrict
  fun_prop

theorem average_error (ha : 0 < a) (hA : A ∈ Set.Icc a M) (hD : D ∈ Set.Icc a M)
    (hθ : |θ| ≤ 1) {g k : Ω → ℝ}
    (hf : Bound μ f A v) (hg : Bound μ g D v) (hk : Bound μ k (A*(D*(1+θ))) v)
    (hm : 0 < m) :
    (∫⁻ x, ENNReal.ofReal ((output a M f g k x - θ)^2) ∂iid m μ) ≤
      ENNReal.ofReal (constant a M * (3*v)/m) := by
  obtain ⟨hf',hf''⟩ := hf.sample_moment hm
  obtain ⟨hg',hg''⟩ := hg.sample_moment hm
  obtain ⟨hk',hk''⟩ := hk.sample_moment hm
  have hp : 0 ≤ constant a M := by unfold constant; positivity
  have hi := ((hf'.add hg').add hk').const_mul (constant a M)
  have hh := ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => by simp only [Pi.zero_apply,Pi.add_apply]; positivity)
  simp only [Pi.add_apply] at hh
  refine le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
    (report_error ha hA hD hθ (sample f x) (sample g x) (sample k x))) ?_
  have hi₂ := hf'.add hg'
  simp only [Pi.add_def] at hi₂
  rw [← hh,integral_const_mul,integral_add hi₂ hk',integral_add hf' hg']
  apply ENNReal.ofReal_le_ofReal
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left ((add_le_add (add_le_add hf'' hg'') hk'').trans_eq (by ring)) hp

end GraphClustering.RowStats
end
