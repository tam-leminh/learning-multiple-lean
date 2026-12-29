module

public import Lemma11
public import GraphRisk
public import Theorem2

/-! The same side information over a prior cube, and projection of observation kernels. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.Early GraphClustering.Interval GraphClustering.Cube GraphClustering.SearchLimit
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {i j : Fin ℓ} {U : Set (Cube.Coords ℓ)} {z x : Point i j g}
variable {r a u δ₀ B₀ B₁ B₂ b α w ξ T : ℝ} {levels : ℕ → ℝ}
variable {h : Region P a u U z r K}


def information (P : Population ℓ) (g : Given) (l : ℝ) : CandidateNet.Info :=
  ⟨if g 0 then P.τ else 0,
    if g 1 then multiplier l * Cube.strength P (Cube.star P) else 0,
    if g 2 then Cube.rStar else 0⟩

omit [NeZero ℓ] in
theorem common_info (h : Region P a u U z r K) (l : ℝ) (x : Point i j g) :
    CandidateNet.supplied g (h.pop l x) = information P g l := by
  have hx := h.member _ (h.inside_mem x)
  unfold CandidateNet.supplied information
  congr 1
  · split
    · exact hx.tau_fixed (by assumption)
    · rfl
  · split
    · change multiplier l * (h.base x).ν = _
      exact congrArg (fun v => multiplier l * v) (hx.nu_fixed (by assumption))
    · rfl
  · split
    · exact hx.root_fixed (by assumption)
    · rfl

omit [NeZero ℓ] in
theorem at_level {E : Degree.Param ℓ} (he : E ∈ F.support) (hp : P.η = E)
    (h : Region P (F.lower E) (F.upper E) U z r K)
    (hl : 0 < l) (x : Point i j g) : h.pop l x ∈ F.atLevel l := by
  have hx := (h.member _ (h.inside_mem x)).bounds
  refine ⟨by rw [h.eta,hp]; exact he,?_,h.signal hl x⟩
  rw [h.eta,hp]
  exact ⟨hx.1.le,hx.2.le⟩

theorem failure_pull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω' → Ω} (hf : Measurable f) (e : Estimator Ω) (M : Measure Ω') [SFinite M]
    (c t : ℝ) :
    failure (M.map f) e c t = failure M (pull hf e) c t := by
  let E : Set (Ω × e.seed) := {w | t < |e.output w - c|}
  have hE : MeasurableSet E := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp (e.measurable.sub measurable_const))
  change (Measure.map f M ⊗ₘ e.random) E =
    (M ⊗ₘ e.random.comap f hf) (Prod.map f id ⁻¹' E)
  rw [Measure.compProd_apply hE,
    Measure.compProd_apply (hE.preimage (hf.prodMap measurable_id)),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hE) hf]
  rfl

omit [NeZero ℓ] in
theorem prior_to_tail {E : Degree.Param ℓ} (he : E ∈ F.support) (hp : P.η = E)
    (h : Region P (F.lower E) (F.upper E) U z r K) (hl : 0 < l)
    (hv : ∀ x, IsProbabilityMeasure (graphView (h.pop l x) m n p))
    {J H : ℝ≥0∞}
    (hbound : ∀ f : Estimator (View (Likelihood.Visible n ℓ) m n p), ∀ y : ℝ≥0∞,
      (∀ᵐ x ∂uniform z r, failure (graphView (h.pop l x) m n p) f
        (h.pop l x).covariance t ≤ y) → J ≤ y + H) :
    J - H ≤ tail F g m n p l t := by
  refine le_iInf fun f => tsub_le_iff_right.mpr ?_
  refine hbound (pull measurable_forget (f (information P g l))) _ ?_
  refine Eventually.of_forall fun x => ?_
  refine le_iSup_of_le (h.pop l x) (le_iSup_of_le (at_level he hp h hl x) ?_)
  have := hv x
  rw [common_info,law,failure_pull measurable_forget]

theorem prior_cube (F : Classes ℓ) (g : Given) :
    ∃ (i j : Fin ℓ) (_ : i < j) (z : Point i j g) (r K : ℝ)
      (P : Population ℓ) (E : Degree.Param ℓ), E ∈ F.support ∧ P.η = E ∧
      Region P (F.lower E) (F.upper E) Set.univ z r K := by
  have hsize := F.size
  let i : Fin ℓ := ⟨0,by omega⟩
  let j : Fin ℓ := ⟨1,by omega⟩
  have hij : i < j := by show (0:ℕ) < 1; decide
  obtain ⟨E,he⟩ := F.nonempty
  obtain ⟨P,hp,hlo,hhi,hb⟩ := F.interior he
  obtain ⟨z,r,K,h⟩ := region hij g (F.weak_pos.trans_le (F.start E he)) hlo hhi
    ((F.stop E he).trans_lt F.strong_lt) hb (U := Set.univ) univ_mem
  exact ⟨i,j,hij,z,r,K,P,E,he,hp,h⟩

end GraphClustering.GraphSample
end
