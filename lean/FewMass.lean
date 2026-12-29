module

public import FewPopulation

/-! Graph mass, conditional mark laws and the original sampling measure. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem crate (η : Param ℓ) (x : Fin n → Label ℓ) (e : Edge n) :
    Continuous fun t => edgeRate η t x e := by
  unfold edgeRate
  by_cases he : e.1 < e.2
  · by_cases hx : (x e.1).2 = (x e.2).2
    · simp only [ite_eq_left he,ite_eq_left hx]
      exact (continuous_const.mul (continuous_const.add continuous_id)).div_const _
    · simp only [ite_eq_left he,ite_eq_right hx]
      exact (continuous_const.mul (continuous_const.sub continuous_id)).div_const _
  · simp only [ite_eq_right he]
    exact continuous_const

theorem cmass (η : Param ℓ) (x : Fin n → Label ℓ) (G : Graph n) (v : Fin n → Fin ℓ) :
    Continuous fun t => Path.jointMass η t x G v := by
  unfold Path.jointMass
  refine (continuous_const.mul (continuous_finsetProd _ fun e _ => ?_)).mul continuous_const
  cases G e <;> simp only [coin,Bool.false_eq_true,ite_false,ite_true]
  · exact continuous_const.sub (crate _ _ _)
  · exact crate _ _ _

theorem mult_meas (η : Param ℓ) (x : Fin n → Label ℓ) (G : Graph n) :
    Measurable fun t => ENNReal.ofReal (Reference.ratio η t x G) *
      ENNReal.ofReal (Reference.edgeProd t (Reference.marks x) G) := by
  have ha : Continuous fun t => Reference.absent η t x G := by
    refine continuous_finsetProd _ fun e _ => ?_
    by_cases he : G e = true
    · simp only [ite_eq_left he]
      exact continuous_const
    · simp only [ite_eq_right he]
      exact continuous_const.sub (crate η x e)
  have hr : Continuous fun t => Reference.ratio η t x G :=
    (continuous_const.mul (continuous_const.mul ha)).div_const _
  have he : Continuous fun t => Reference.edgeProd t (Reference.marks x) G := by
    unfold Reference.edgeProd PairCount.edge
    fun_prop
  exact hr.measurable.ennreal_ofReal.mul he.measurable.ennreal_ofReal

theorem mvertex (h : Region P a u U z r K) (l : ℝ) (n : ℕ) :
    Measurable fun x => Empirical.law (h.pop l x) n := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [Empirical.law,vertexLaw,h.eta,sum_apply,smul_apply,smul_eq_mul]
  refine measurable_fun_sum _ fun v _ => measurable_fun_sum _ fun G _ =>
    measurable_fun_sum _ fun w _ =>
      (((cmass P.η v G w).measurable.comp (mtau h l)).ennreal_ofReal).mul ?_
  have hm : Measurable fun y : Fin n → ℝ => ((v,G,w),y) := measurable_const.prodMk measurable_id
  exact (Measure.measurable_coe hS).comp ((Measure.measurable_map _ hm).comp (mloads h l v))

theorem mmark (h : Region P a u U z r K) (l : ℝ) (o : Likelihood.Visible n ℓ) :
    Measurable fun x => graphMark (h.pop l x) o := by
  apply Measure.measurable_of_measurable_coe
  intro S hS
  simp only [graphMark,Likelihood.postLaw,h.eta,sum_apply,smul_apply,smul_eq_mul]
  refine measurable_fun_sum _ fun v _ => measurable_const.mul ?_
  have hm : Measurable fun y : Fin n → ℝ => (v,y) := measurable_const.prodMk measurable_id
  exact (Measure.measurable_coe hS).comp ((Measure.measurable_map _ hm).comp (mloads h l v))

theorem msource [NeZero ℓ] (h : Region P a u U z r K) (l : ℝ)
    (hp : ∀ x, IsProbabilityMeasure (Empirical.law (h.pop l x) n)) (p : ℕ) :
    Measurable (fun x => graphSource (h.pop l x) n p) ∧
      ∀ x, IsProbabilityMeasure (graphSource (h.pop l x) n p) := by
  have hm : Measurable (fun x => Likelihood.drawLaw (h.pop l x) n p) :=
    mproduct (measurable_const (a := stdGaussian (Probe.E p))) (mvertex h l n)
  refine ⟨(Measure.measurable_map _ mencode).comp hm,fun x => ⟨?_⟩⟩
  rw [graphSource,Measure.map_apply mencode MeasurableSet.univ,Set.preimage_univ,
    Likelihood.drawLaw,measure_univ]

end GraphClustering.Few
end
