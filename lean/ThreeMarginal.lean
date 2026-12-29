module

public import Lemma28

/-! Observation densities on restricted samples and the integral of their product. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)
variable {K : ℝ} {z : E n} {w : E p}
variable {b : ℝ} {v : E p}
variable {A B : (E p × E n) × Data n p → ℝ≥0∞}


abbrev Obs (n p : ℕ) := (E p × E n) × Data n p

def term (K : ℝ) (A : Obs n p → ℝ≥0∞) (Y : Data n p) (w : E p) (z : E n) :=
  if Keep r θ K w z then likelihood (M r θ w z) Y * A ((w,z),Y) else 0

def L (K : ℝ) (A : Obs n p → ℝ≥0∞) (Y : Data n p) :=
  ∫⁻ x, term r θ K A Y x.1 x.2 ∂base p n

def jointTest (A B : Obs n p → ℝ≥0∞) : Test n p :=
  fun u => A ((u.1.1,u.2.1.1),u.2.2) * B ((u.1.2,u.2.1.2),u.2.2)

theorem mjointTest (hA : Measurable A) (hB : Measurable B) : Measurable (jointTest A B) :=
  (hA.comp ((measurable_fst.fst.prodMk measurable_snd.fst.fst).prodMk measurable_snd.snd)).mul
    (hB.comp ((measurable_fst.snd.prodMk measurable_snd.fst.snd).prodMk measurable_snd.snd))

theorem mterm {Ω : Type} [MeasurableSpace Ω] {g : Ω → E p} {x : Ω → E n} {u : Ω → Data n p}
    (hA : Measurable A) (K : ℝ) (hu : Measurable u) (hg : Measurable g) (hx : Measurable x) :
    Measurable (fun t => term r θ K A (u t) (g t) (x t)) :=
  Measurable.ite (mkeep r θ hg hx K) ((mlike (mM r θ hg hx) hu).mul
    (hA.comp ((hg.prodMk hx).prodMk hu))) measurable_const

theorem mL (K : ℝ) (hA : Measurable A) : Measurable (L r θ K A) :=
  Measurable.lintegral_prod_right' (mterm r θ hA K measurable_fst measurable_snd.fst
    measurable_snd.snd)


theorem mix_swap {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (u : β → α → ℝ≥0∞) (hu : Measurable (Function.uncurry u))
    {f : β → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y, (∫⁻ x, u y x ∂μ) * f y ∂ν) = ∫⁻ x, ∫⁻ y, u y x * f y ∂ν ∂μ := by
  have he (y : β) : (∫⁻ x, u y x ∂μ) * f y = ∫⁻ x, u y x * f y ∂μ :=
    (lintegral_mul_const _ (show Measurable (u y) from hu.comp
      (measurable_const.prodMk measurable_id))).symm
  simp_rw [he]
  exact lintegral_lintegral_swap (f := fun y x => u y x * f y)
    (hu.mul (hf.comp measurable_fst)).aemeasurable

theorem term_shift (K : ℝ) (hA : Measurable A) {f : Data n p → ℝ≥0∞} (hf : Measurable f)
    (x : E p × E n) :
    (∫⁻ Y, term r θ K A Y x.1 x.2 * f Y ∂stdGaussian (Data n p)) =
      ∫⁻ Z, (if Keep r θ K x.1 x.2 then A (x,Z+M r θ x.1 x.2)*f (Z+M r θ x.1 x.2)
        else 0) ∂stdGaussian (Data n p) := by
  by_cases hx : Keep r θ K x.1 x.2
  · simp only [term,ite_eq_left hx,mul_assoc]
    exact shift (M r θ x.1 x.2) (f := fun Y => A (x,Y)*f Y)
      ((hA.comp ((measurable_const (a := x)).prodMk measurable_id)).mul hf)
  · simp [term,hx]

theorem observation_law (K : ℝ) (hA : Measurable A) {f : Data n p → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ Y, L r θ K A Y * f Y ∂stdGaussian (Data n p)) =
      ∫⁻ x, ∫⁻ Z, (if Keep r θ K x.1 x.2 then
        A (x,Z+M r θ x.1 x.2)*f (Z+M r θ x.1 x.2) else 0)
        ∂stdGaussian (Data n p) ∂base p n := by
  have hm : Measurable (Function.uncurry (fun Y (x : E p × E n) => term r θ K A Y x.1 x.2)) :=
    mterm r θ hA K measurable_fst measurable_snd.fst measurable_snd.snd
  exact (mix_swap (base p n) (stdGaussian (Data n p)) _ hm hf).trans
    (lintegral_congr (term_shift r θ K hA hf))

theorem factor_at (K : ℝ) (hA : Measurable A) (hB : Measurable B) (Y : Data n p) :
    (∫⁻ w, ∫⁻ x, kernelAt r θ ϕ K (jointTest A B) w.1 w.2 x.1 x.2 Y
      ∂pairLaw n ∂pairLaw p) = L r θ K A Y * L r ϕ K B Y := by
  have hm (w : E p) (v : E p) (z x : E n) :
      kernelAt r θ ϕ K (jointTest A B) w v z x Y =
        term r θ K A Y w z * term r ϕ K B Y v x := by
    by_cases ha : Keep r θ K w z <;> by_cases hb : Keep r ϕ K v x <;>
      simp [kernelAt,jointTest,term,ha,hb,mul_mul_mul_comm]
  have ha : Measurable (fun t : E p × E n => term r θ K A Y t.1 t.2) :=
    mterm r θ hA K measurable_const measurable_fst measurable_snd
  have hb : Measurable (fun t : E p × E n => term r ϕ K B Y t.1 t.2) :=
    mterm r ϕ hB K measurable_const measurable_fst measurable_snd
  rw [L,L,base,lintegral_prod _ ha.aemeasurable,lintegral_prod _ hb.aemeasurable,
    ← lintegral_prod_mul ha.lintegral_prod_right'.aemeasurable
      hb.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun w => ?_
  simp only [hm]
  exact lintegral_prod_mul
    (f := term r θ K A Y w.1) (g := term r ϕ K B Y w.2)
    (mterm r θ hA K measurable_const measurable_const measurable_id).aemeasurable
    (mterm r ϕ hB K measurable_const measurable_const measurable_id).aemeasurable

theorem triple_swap {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ρ : Measure γ) [SFinite μ] [SFinite ν] [SFinite ρ]
    (f : α × β × γ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, ∫⁻ z, ∫⁻ Y, f (w,z,Y) ∂ρ ∂ν ∂μ) = ∫⁻ Y, ∫⁻ w, ∫⁻ z, f (w,z,Y) ∂ν ∂μ ∂ρ := by
  have hm : Measurable (fun h : (α × β) × γ => f (h.1.1,h.1.2,h.2)) :=
    hf.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  refine Eq.trans ?_ (Eq.trans (lintegral_lintegral_swap (μ := μ.prod ν) (ν := ρ)
    (f := fun x y => f (x.1,x.2,y)) hm.aemeasurable) ?_)
  · exact (lintegral_prod _ hm.lintegral_prod_right'.aemeasurable).symm
  · apply lintegral_congr
    intro Y
    exact lintegral_prod _ (hf.comp (measurable_fst.prodMk
      (measurable_snd.prodMk (measurable_const (a := Y))))).aemeasurable

instance pair_prob : IsProbabilityMeasure (pairLaw p) := by unfold pairLaw; infer_instance

theorem product_integral (K : ℝ) (hp : 1 < p) (hA : Measurable A) (hB : Measurable B) :
    (∫⁻ y, angleDensity r θ ϕ K (jointTest A B) y) =
      ∫⁻ Y, L r θ K A Y * L r ϕ K B Y ∂stdGaussian (Data n p) := by
  let F := jointTest A B
  let f (x : Record n p) := kernelAt r θ ϕ K F x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2
  have hf : Measurable f := mkernelAt r θ ϕ K (mjointTest hA hB) measurable_fst.fst
    measurable_fst.snd measurable_snd.fst.fst measurable_snd.fst.snd measurable_snd.snd
  rw [angleDensity,← density_int hp (mproductWeight r θ ϕ K (mjointTest hA hB))]
  refine Eq.trans ?_ ((triple_swap (pairLaw p) (pairLaw n) (stdGaussian (Data n p))
    f hf).trans (lintegral_congr (factor_at r θ ϕ K hA hB)))
  apply lintegral_congr
  intro w
  have he : Measurable (fun q : (E n × E n) × Data n p => f (w,q)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_prod _ he.lintegral_prod_right'.aemeasurable).symm

end GraphClustering.Three
end
