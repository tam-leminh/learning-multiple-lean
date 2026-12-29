module

public import Lemma16First
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Integral.Prod

/-! Gaussian vectors on product spaces. A pair of independent copies
has block diagonal covariance. Adding one common Gaussian variable adds its
variance to every covariance entry. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GaussianSurvive

open Real MeasureTheory ProbabilityTheory GaussianOrder
open scoped Topology NNReal ENNReal Classical ProbabilityTheory

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {P : Measure Ω}
  {X : Ω → ι → ℝ} {R : ι → ι → ℝ} {k r : ℝ}


structure Centered (P : Measure Ω) (X : Ω → ι → ℝ) (R : ι → ι → ℝ) : Prop where
  meas : Measurable X
  gauss : HasGaussianLaw X P
  mean : ∀ i, (∫ ω, X ω i ∂P) = 0
  covar : ∀ i j, cov[fun ω => X ω i, fun ω => X ω j; P] = R i j

def pair (X : Ω → ι → ℝ) (ω : Ω × Ω) (x : Bool × ι) :=
  if x.1 then X ω.1 x.2 else X ω.2 x.2

def blocks (R : ι → ι → ℝ) (i j : Bool × ι) := if i.1 = j.1 then R i.2 j.2 else 0

def shift (X : Ω → ι → ℝ) (ω : ℝ × Ω) (i : ι) := ω.1 + X ω.2 i

theorem cross_cov {Ω' : Type*} [MeasurableSpace Ω'] {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {f : Ω → ℝ} {g : Ω' → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 Q) :
    cov[fun ω => f ω.1, fun ω => g ω.2; P.prod Q] = 0 := by
  exact (indepFun_prod₀ hf.aemeasurable hg.aemeasurable).covariance_eq_zero
    (hf.comp_measurePreserving measurePreserving_fst)
    (hg.comp_measurePreserving measurePreserving_snd)

theorem Centered.pair_law (h : Centered P X R) :
    Centered (P.prod P) (pair X) (blocks R) := by
  let _ := h.gauss.isProbabilityMeasure
  have hl : MeasurePreserving Prod.fst (P.prod P) P := measurePreserving_fst
  have hr : MeasurePreserving Prod.snd (P.prod P) P := measurePreserving_snd
  have hm (i : ι) := (measurable_pi_apply i).comp h.meas
  refine ⟨Measurable.of_eval ?_, ?_, ?_, ?_⟩
  · rintro ⟨b,i⟩
    cases b
    · exact (hm i).comp measurable_snd
    · exact (hm i).comp measurable_fst
  · have hg := (indepFun_prod₀ h.gauss.aemeasurable h.gauss.aemeasurable).hasGaussianLaw
      (pull_law h.gauss hl) (pull_law h.gauss hr)
    let L : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (Bool × ι → ℝ) := .pi fun i =>
      (ContinuousLinearMap.proj i.2).comp
        (if i.1 then ContinuousLinearMap.fst ℝ _ _ else ContinuousLinearMap.snd ℝ _ _)
    convert hg.map L using 1
    funext ω i
    rcases i with ⟨b,i⟩
    cases b <;> rfl
  · rintro ⟨b,i⟩
    cases b
    · exact (pull_mean h.gauss hr i).trans (h.mean i)
    · exact (pull_mean h.gauss hl i).trans (h.mean i)
  · rintro ⟨b,i⟩ ⟨d,j⟩
    have hz (x y : ι) := cross_cov (coordinate_law h.gauss x).memLp_two
      (coordinate_law h.gauss y).memLp_two
    cases b <;> cases d
    · exact (pull_cov h.gauss hr i j).trans (h.covar i j)
    · exact (covariance_comm _ _).trans (hz j i)
    · exact hz i j
    · exact (pull_cov h.gauss hl i j).trans (h.covar i j)

theorem add_covariance {P : Measure Ω} [IsProbabilityMeasure P] {f g h : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) (hh : MemLp h 2 P)
    (hl : cov[f,g;P] = 0) (hr : cov[f,h;P] = 0) :
    cov[fun ω => f ω + g ω, fun ω => f ω + h ω;P] = Var[f;P] + cov[g,h;P] := by
  change cov[f+g,f+h;P] = _
  rw [covariance_add_left hf hg (hf.add hh), covariance_add_right hf hf hh,
    covariance_add_right hg hf hh,covariance_self hf.aemeasurable,hr,covariance_comm g f,hl,add_zero,zero_add]

theorem Centered.shift_law (h : Centered P X R) (t : ℝ≥0) :
    Centered ((gaussianReal 0 t).prod P) (shift X) (fun i j => (t:ℝ) + R i j) := by
  let _ := h.gauss.isProbabilityMeasure
  let G := gaussianReal 0 t
  have hl : MeasurePreserving Prod.fst (G.prod P) G := measurePreserving_fst
  have hr : MeasurePreserving Prod.snd (G.prod P) P := measurePreserving_snd
  have hm (i : ι) := (measurable_pi_apply i).comp h.meas
  have hG : HasLaw Prod.fst (gaussianReal 0 t) (G.prod P) := hl.hasLaw
  have hu := hG.hasGaussianLaw.memLp_two
  let V := fun i (ω : ℝ × Ω) => X ω.2 i
  have hv (i : ι) : MemLp (V i) 2 (G.prod P) :=
    (coordinate_law (pull_law h.gauss hr) i).memLp_two
  refine ⟨Measurable.of_eval (fun i => measurable_fst.add ((hm i).comp measurable_snd)),
    ?_, ?_, ?_⟩
  · have hi : IndepFun Prod.fst (X ∘ Prod.snd) (G.prod P) :=
      indepFun_prod₀ measurable_id.aemeasurable h.gauss.aemeasurable
    have hg := hi.hasGaussianLaw hG.hasGaussianLaw (pull_law h.gauss hr)
    let L : (ℝ × (ι → ℝ)) →L[ℝ] (ι → ℝ) := .pi fun i =>
      ContinuousLinearMap.fst ℝ _ _ +
        (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    exact hg.map L
  · intro i
    change (∫ ω, ω.1 + X ω.2 i ∂G.prod P) = 0
    have hi : Integrable (fun ω => X ω.2 i) (G.prod P) := (hv i).integrable (by norm_num)
    rw [integral_add hG.hasGaussianLaw.integrable hi, pull_mean h.gauss hr,
      h.mean,add_zero]
    exact (hG.integral_comp (f := id) measurable_id.aestronglyMeasurable).trans
      integral_id_gaussianReal
  · intro i j
    have hi : IndepFun Prod.fst (X ∘ Prod.snd) (G.prod P) :=
      indepFun_prod₀ measurable_id.aemeasurable h.gauss.aemeasurable
    have hz (x : ι) : cov[Prod.fst, V x; G.prod P] = 0 := by
      have hx : IndepFun Prod.fst (V x) (G.prod P) := hi.comp measurable_id (measurable_pi_apply x)
      exact hx.covariance_eq_zero hu (hv x)
    refine (add_covariance hu (hv i) (hv j) (hz i) (hz j)).trans ?_
    rw [hG.variance_eq,variance_id_gaussianReal]
    exact congrArg ((t:ℝ) + ·) ((pull_cov h.gauss hr i j).trans (h.covar i j))

end GraphClustering.GaussianSurvive
end
