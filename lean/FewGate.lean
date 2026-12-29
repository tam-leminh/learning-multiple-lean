module

public import FewWalk
public import FewEmpirical

/-! The graph sampling event and the initial density are jointly measurable. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}
variable [NeZero ℓ] {G : Graph n} {w : Fin n → Fin ℓ}


theorem mset (h : Region P a u U z r K) (hl : 0 < l)
    (hr : ∀ x, Reference.Range (h.pop l x) δ T)
    (B₁ B₂ D c η : ℝ) (n : ℕ) :
    MeasurableSet {v : Point i j g × Vertex n ℓ |
      v.2 ∈ graphSet (h.pop l v.1) n δ T B₁ B₂ D c η} := by
  simp only [graphSet,chosen,dite_eq_left (hr _),initial,Set.mem_inter_iff,Set.mem_ofPred_eq]
  exact (mwalk h hl hr B₁ B₂ D c n).inter (mempirical h hr _)

theorem mgate (h : Region P a u U z r K) (hl : 0 < l)
    (hr : ∀ x, Reference.Range (h.pop l x) δ T)
    (B₁ B₂ D c η : ℝ) (o : Visible n ℓ) (p : ℕ) :
    MeasurableSet {v : Point i j g × Hidden n p ℓ |
      (o,v.2) ∈ graphEvent (graphSet (h.pop l v.1) n δ T B₁ B₂ D c η) (radius η) p} := by
  rcases o with _|⟨G,w⟩
  · simp [graphEvent]
  have hm : Measurable fun v : Point i j g × Hidden n p ℓ =>
      (v.1,(v.2.2.1,G,w),v.2.2.2) :=
    measurable_fst.prodMk ((measurable_snd.snd.fst.prodMk measurable_const).prodMk
      measurable_snd.snd.snd)
  exact (mradial measurable_snd.fst (radius η)).inter
    ((mset h hl hr B₁ B₂ D c η n).preimage hm)

theorem mapplyFinite {Y Ω W : Type} [MeasurableSpace Y] [MeasurableSpace Ω]
    [MeasurableSpace W] [Fintype Y] [MeasurableSingletonClass Y] (f : Ω → Y → W)
    (hf : ∀ y, Measurable fun x => f x y) {a : Ω → Y} (ha : Measurable a) :
    Measurable fun x => f x (a x) := by
  have hm : Measurable fun z : Y × Ω => f z.2 z.1 := measurable_from_prod_countable_right hf
  exact hm.comp (ha.prodMk measurable_id)

theorem minitial (h : Region P a u U z r K) (hl : 0 < l)
    (hr : ∀ x, Reference.Range (h.pop l x) δ T)
    (B₁ B₂ D c η : ℝ) (o : Visible n ℓ) (p : ℕ) :
    Measurable fun v : Point i j g × Hidden n p ℓ =>
      graphWeight (h.pop l v.1) (graphSet (h.pop l v.1) n δ T B₁ B₂ D c η) (radius η) o v.2 := by
  let f := fun v : Point i j g × Hidden n p ℓ =>
    o.elim (0:ℝ≥0∞) (fun q => Reference.graphMult (h.pop l v.1) q.1 v.2.2.1)
  have hf : Measurable f := by
    unfold f
    rcases o with _|⟨G,w⟩
    · exact measurable_const
    simp only [Option.elim,Reference.graphMult,h.eta]
    refine mapplyFinite (fun v : Point i j g × Hidden n p ℓ => fun x : Likelihood.Draw n ℓ =>
      ENNReal.ofReal (Reference.ratio P.η (h.pop l v.1).τ x G) *
      ENNReal.ofReal (Reference.edgeProd (h.pop l v.1).τ (Reference.marks x) G)) ?_
      measurable_snd.snd.fst
    exact fun x => (mult_meas P.η x G).comp ((mtau h l).comp measurable_fst)
  convert hf.indicator (mgate h hl hr B₁ B₂ D c η o p) using 1
  funext v
  simp only [graphWeight,Set.indicator,Set.mem_ofPred_eq,f]

omit [NeZero ℓ] in
theorem msignal_joint (h : Region P a u U z r K) (l : ℝ) (n p : ℕ) :
    Measurable fun v : Point i j g × Hidden n p ℓ =>
      Likelihood.signal (h.pop l v.1) v.2.1 v.2.2.1 v.2.2.2 := by
  have hs : Measurable fun v : Mark n ℓ => signed v.1 v.2 := by
    apply measurable_from_prod_countable_right
    intro x
    exact (show Continuous (signed x) by unfold signed; fun_prop).measurable
  exact variable_feature (hs.comp measurable_snd.snd) measurable_snd.fst
    ((mstrength h l).comp measurable_fst)

end GraphClustering.Few
end
