module

public import GaussianShift
public import AngleMean

/-! Finite products of nonnegative integrals and shifts of independent Gaussian matrices. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {X : Type} [MeasurableSpace X]

theorem pi_int (μ : Fin m → Measure X) [∀ i, SigmaFinite (μ i)]
    {f : Fin m → X → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction m with
  | zero => simp [lintegral_const]
  | succ m ih =>
    let F (z : X × (Fin m → X)) := f 0 z.1 * ∏ i, f i.succ (z.2 i)
    have hm : Measurable (fun x : Fin m → X => ∏ i, f i.succ (x i)) :=
      measurable_fun_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    have hF : Measurable F := ((hf 0).comp measurable_fst).mul (hm.comp measurable_snd)
    have he := (measurePreserving_piFinSuccAbove μ 0).lintegral_comp hF
    rw [Fin.prod_univ_succ,← ih (fun i => μ i.succ) (f := fun i => f i.succ)
      (fun i => hf i.succ),← lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable]
    refine Eq.trans ?_ he
    apply lintegral_congr
    intro x
    rw [Fin.prod_univ_succ]
    rfl

omit [MeasurableSpace X] in
theorem rect_indicator (s : Fin m → Set X) (x : Fin m → X) :
    (Set.univ.pi s).indicator (1 : (Fin m → X) → ℝ≥0∞) x =
      ∏ i, (s i).indicator (1 : X → ℝ≥0∞) (x i) := by
  by_cases h : ∀ i, x i ∈ s i
  · simp [Set.mem_pi,h]
  · have hx : x ∉ Set.univ.pi s := by simpa [Set.mem_pi] using h
    rw [Set.indicator_of_notMem hx]
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact (Finset.prod_eq_zero (mem_univ i) (Set.indicator_of_notMem hi _)).symm

theorem ind_mul {α : Type} (s : Set α) (f : α → ℝ≥0∞) (x : α) :
    s.indicator (1 : α → ℝ≥0∞) x * f x = s.indicator f x := by
  by_cases h : x ∈ s <;> simp [h]

theorem pi_density (μ ν : Fin m → Measure X) [∀ i, SigmaFinite (μ i)]
    [∀ i, SigmaFinite (ν i)] {d : Fin m → X → ℝ≥0∞} (hd : ∀ i, Measurable (d i))
    (h : ∀ i (s : Set X), MeasurableSet s → (∫⁻ x in s, d i x ∂μ i) = ν i s) :
    (Measure.pi μ).withDensity (fun x => ∏ i, d i (x i)) = Measure.pi ν := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have hf (i : Fin m) : Measurable ((s i).indicator (d i)) := (hd i).indicator (hs i)
  refine Eq.trans ?_ ((pi_int μ hf).trans ?_)
  · apply lintegral_congr
    intro x
    rw [← ind_mul,rect_indicator,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => ind_mul _ _ _
  · exact prod_congr rfl fun i _ => (lintegral_indicator (hs i) _).trans (h i _ (hs i))

abbrev iid (m : ℕ) (μ : Measure X) := Measure.pi (fun _ : Fin m => μ)

abbrev ArrayData (m n p : ℕ) := Fin m → Data n p
abbrev standard (m n p : ℕ) := iid m (stdGaussian (Data n p))

theorem shift_set (u : Data n p) (s : Set (Data n p)) (hs : MeasurableSet s) :
    (∫⁻ x in s, likelihood u x ∂stdGaussian (Data n p)) =
    ((stdGaussian (Data n p)).map (fun x => x + u)) s := by
  rw [← lintegral_indicator_one hs,lintegral_map (measurable_one.indicator hs)
    (show Measurable (fun x => x + u) from measurable_id.add measurable_const),
    ← shift u (measurable_one.indicator hs),
    ← lintegral_indicator hs]
  exact lintegral_congr fun x => ((mul_comm _ _).trans (ind_mul s (likelihood u) x)).symm

theorem pi_shift (u : ArrayData m n p) {f : ArrayData m n p → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y, (∏ i, likelihood (u i) (Y i)) * f Y ∂standard m n p) =
    ∫⁻ Z, f (Z + u) ∂standard m n p := by
  have hd (i : Fin m) : Measurable (likelihood (u i)) := mlike measurable_const measurable_id
  have h : Measurable (fun Y : ArrayData m n p => ∏ i, likelihood (u i) (Y i)) :=
    measurable_fun_prod _ fun i _ => (hd i).comp (measurable_pi_apply i)
  have hi (i : Fin m) : Measurable (fun x => x + u i) := measurable_id.add measurable_const
  refine (lintegral_withDensity_eq_lintegral_mul _ h hf).symm.trans ?_
  rw [standard,iid,pi_density _ _ hd (fun i => shift_set (u i)),← Measure.pi_map_pi
    (fun i => (hi i).aemeasurable),lintegral_map hf
    (show Measurable (fun Y : ArrayData m n p => fun i => Y i + u i) from
      Measurable.of_eval fun i => (hi i).comp (measurable_pi_apply i))]
  rfl

theorem pi_kernel (u v : ArrayData m n p) {f : ArrayData m n p → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y, ((∏ i, likelihood (u i) (Y i)) * (∏ i, likelihood (v i) (Y i))) * f Y
      ∂standard m n p) =
    (∏ i, ex ⟪u i, v i⟫) * ∫⁻ Z, f (Z + (u + v)) ∂standard m n p := by
  have h : Measurable (fun Y : ArrayData m n p =>
      (∏ i, likelihood ((u + v) i) (Y i)) * f Y) :=
    (measurable_fun_prod _ fun i _ => mlike measurable_const (measurable_pi_apply i)).mul hf
  rw [← pi_shift _ hf,← lintegral_const_mul _ h]
  apply lintegral_congr
  intro Y
  rw [← prod_mul_distrib]
  simp only [like_product,Pi.add_apply,prod_mul_distrib,mul_assoc]


end GraphClustering.Replicate
end
