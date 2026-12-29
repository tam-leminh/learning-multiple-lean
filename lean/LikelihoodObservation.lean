module

public import LikelihoodGraph

/-! Observation densities for restrictions with arbitrary nonnegative further weights. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {d : Fin n → ℕ}
variable {f k : Extra n p ℓ}


def trueTest (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ) (f : Extra n p ℓ)
    (r : E p × Vertex n ℓ) :=
  if r ∈ event U H p then
    ∫⁻ Y, f r.2.1.2.1 r.2.1.2.2 ((r.1,r.2.1.1,r.2.2),Y+signal P r.1 r.2.1.1 r.2.2)
      ∂stdGaussian (Data n p)
  else 0

theorem mtrueTest (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ) (hf : Good f) :
    Measurable (trueTest P U H f) := by
  let J := Draw n ℓ × Graph n × Aux n ℓ
  have hm : Measurable (fun r : J × ((E p × Loads n) × Data n p) =>
      f r.1.2.1 r.1.2.2 ((r.2.1.1,r.1.1,r.2.1.2),r.2.2+
        signal P r.2.1.1 r.1.1 r.2.1.2)) := by
    exact measurable_from_prod_countable_right fun x => (hf x.2.1 x.2.2).comp
      ((measurable_fst.fst.prodMk ((measurable_const (a := x.1)).prodMk measurable_fst.snd)).prodMk
        (measurable_snd.add (msignal P x.1 measurable_fst.fst measurable_fst.snd)))
  refine Measurable.ite (mevent hU H p) ?_ measurable_const
  exact (hm.comp (measurable_fst.snd.fst.prodMk
    ((measurable_fst.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd))).lintegral_prod_right'

theorem term_shift (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ) (hf : Good f)
    (g : Graph n) (a : Aux n ℓ) (w : E p) (m : Mark n ℓ) :
    (∫⁻ Y, termOne P U H f g a ((w,m),Y) ∂stdGaussian (Data n p)) =
      graphMult P g m.1 * trueTest P U H f (w,(m.1,g,a),m.2) := by
  have he : (w,(m.1,g,a),m.2) ∈ event U H p ↔ Keep U H g a w m.1 m.2 := Iff.rfl
  by_cases h : Keep U H g a w m.1 m.2
  · simp only [termOne,term,trueTest,he,ite_eq_left h,mul_assoc]
    rw [lintegral_const_mul' _ _ (mult_finite P g m.1)]
    exact congrArg (_ * ·) (shift _ (f := fun Y => f g a ((w,m),Y))
      ((hf g a).comp (measurable_const.prodMk measurable_id)))
  · simp [termOne,term,trueTest,he,h]

theorem observation_law [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (hU : MeasurableSet U) (H : ℝ) (hf : Good f) :
    reference P (L P U H f) = ∫⁻ r, trueTest P U H f r ∂drawLaw P n p := by
  rw [draw_int s h (mtrueTest P hU H hf),reference]
  refine congrArg (shared P) (funext fun g => funext fun a => ?_)
  have hm : Measurable (fun r : E p × Mark n ℓ × Data n p => termOne P U H f g a
      ((r.1,r.2.1),r.2.2)) := (mtermOne P hU H hf g a).comp
        ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd)
  exact (Three.triple_swap _ _ _ _ hm).symm.trans (lintegral_congr fun w =>
    lintegral_congr fun m => term_shift P U H hf g a w m)

theorem probability_retained [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (hU : MeasurableSet U) (H : ℝ) (p : ℕ) :
    reference P (L P U H (p := p) 1) = drawLaw P n p (event U H p) := by
  rw [observation_law s h hU H good_one,← lintegral_indicator_one (mevent hU H p)]
  refine lintegral_congr fun r => ?_
  simp [trueTest,Set.indicator]

abbrev Observable (n p ℓ : ℕ) := Graph n → Aux n ℓ → Data n p → ℝ≥0∞

def further (f : Extra n p ℓ) (u : Observable n p ℓ) : Extra n p ℓ :=
  fun g a r => f g a r * u g a r.2

theorem observation_test [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (hU : MeasurableSet U) (H : ℝ) (hf : Good f)
    {u : Observable n p ℓ} (hu : ∀ g a, Measurable (u g a)) :
    reference P (fun g a Y => L P U H f g a Y * u g a Y) =
      ∫⁻ r, trueTest P U H (further f u) r ∂drawLaw P n p := by
  have hk : Good (further f u) :=
    fun g a => (hf g a).mul ((hu g a).comp measurable_snd)
  rw [← observation_law s h hU H hk]
  refine congrArg (reference P) (funext fun g => funext fun a => funext fun Y => ?_)
  have hm : Measurable (fun r => termOne P U H f g a (r,Y)) :=
    (mtermOne P hU H hf g a).comp (measurable_id.prodMk measurable_const)
  rw [L,← lintegral_mul_const _ (hm.lintegral_prod_right' (ν := postLaw P (degree g)))]
  refine lintegral_congr fun w => ?_
  rw [← lintegral_mul_const _ (show Measurable (fun m => termOne P U H f g a ((w,m),Y))
    from hm.comp (measurable_const.prodMk measurable_id))]
  exact lintegral_congr fun m => mul_assoc _ _ _

end GraphClustering.Likelihood
end
