module

public import LikelihoodSwap

/-! The integral of the angle density is the cross moment of the two observation likelihoods. -/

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


abbrev RecordOne (n p ℓ : ℕ) := (E p × Mark n ℓ) × Data n p
abbrev Extra (n p ℓ : ℕ) := Graph n → Aux n ℓ → RecordOne n p ℓ → ℝ≥0∞

def Good (f : Extra n p ℓ) := ∀ g a, Measurable (f g a)

def termOne (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ) (f : Extra n p ℓ)
    (g : Graph n) (a : Aux n ℓ) (r : RecordOne n p ℓ) :=
  term P U H g a r.1.1 r.1.2.1 r.1.2.2 r.2 * f g a r

def L (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ) (f : Extra n p ℓ)
    (g : Graph n) (a : Aux n ℓ) (Y : Data n p) :=
  ∫⁻ w, ∫⁻ m, termOne P U H f g a ((w,m),Y) ∂postLaw P (degree g) ∂stdGaussian (E p)

def both (f k : Extra n p ℓ) : Test n p ℓ :=
  fun g a x j r => f g a ((r.1.1,x,r.2.1.1),r.2.2) * k g a ((r.1.2,j,r.2.1.2),r.2.2)

def reference (P : Population ℓ) (h : Graph n → Aux n ℓ → Data n p → ℝ≥0∞) :=
  shared P fun g a => ∫⁻ Y, h g a Y ∂stdGaussian (Data n p)

variable {f k : Extra n p ℓ}


theorem good_one : Good (1 : Extra n p ℓ) := fun _ _ => measurable_one

theorem both_valid (hf : Good f) (hk : Good k) : Valid (both f k) := by
  intro g a x j
  exact ((hf g a).comp ((measurable_fst.fst.prodMk
    (measurable_const.prodMk measurable_snd.fst.fst)).prodMk measurable_snd.snd)).mul
    ((hk g a).comp ((measurable_fst.snd.prodMk
      (measurable_const.prodMk measurable_snd.fst.snd)).prodMk measurable_snd.snd))

theorem mtermOne (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ) (hf : Good f) :
    Good (termOne P U H f) := by
  intro g a
  have hm : Measurable (fun r : Draw n ℓ × RecordOne n p ℓ =>
      term P U H g a r.2.1.1 r.1 r.2.1.2.2 r.2.2) :=
    measurable_from_prod_countable_right fun x =>
      mterm P hU H g a x measurable_fst.fst measurable_fst.snd.snd measurable_snd
  exact (hm.comp (measurable_fst.snd.fst.prodMk measurable_id)).mul (hf g a)

theorem mL [NeZero ℓ] (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ)
    (hf : Good f) (g : Graph n) (a : Aux n ℓ) : Measurable (L P U H f g a) := by
  have hm : Measurable (fun r : (Data n p × E p) × Mark n ℓ =>
      termOne P U H f g a ((r.1.2,r.2),r.1.1)) :=
    (mtermOne P hU H hf g a).comp
      ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst)
  exact hm.lintegral_prod_right'.lintegral_prod_right'

theorem factor_at [NeZero ℓ] (P Q : Population ℓ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (H : ℝ) (hf : Good f) (hk : Good k)
    (g : Graph n) (a : Aux n ℓ) (Y : Data n p) :
    atData P Q (integrand P Q U V H (both f k)) g a Y = L P U H f g a Y * L Q V H k g a Y := by
  have hm : Measurable (fun r => termOne P U H f g a (r,Y)) := (mtermOne P hU H hf g a).comp (measurable_id.prodMk (measurable_const (a := Y)))
  have hn : Measurable (fun r => termOne Q V H k g a (r,Y)) := (mtermOne Q hV H hk g a).comp (measurable_id.prodMk (measurable_const (a := Y)))
  rw [L,L,← lintegral_prod_mul
    (hm.lintegral_prod_right' (ν := postLaw P (degree g))).aemeasurable
    (hn.lintegral_prod_right' (ν := postLaw Q (degree g))).aemeasurable]
  refine lintegral_congr fun r => ?_
  have h₁ := hm.comp ((measurable_const (a := r.1)).prodMk measurable_id)
  have h₂ := hn.comp ((measurable_const (a := r.2)).prodMk measurable_id)
  refine Eq.trans ?_ (lintegral_prod_mul h₁.aemeasurable h₂.aemeasurable)
  refine lintegral_congr fun m => ?_
  exact mul_mul_mul_comm _ _ _ _

theorem product_integral [NeZero ℓ] (P Q : Population ℓ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (H : ℝ) (hf : Good f) (hk : Good k) (hp : 1 < p) :
    (∫⁻ y, angleDensity P Q U V H (both f k) y) =
      reference P fun g a Y => L P U H f g a Y * L Q V H k g a Y := by
  rw [mass_integral P Q hU hV H (both_valid hf hk) hp]
  simp_rw [factor_at P Q hU hV H hf hk]
  rfl

end GraphClustering.Likelihood
end
