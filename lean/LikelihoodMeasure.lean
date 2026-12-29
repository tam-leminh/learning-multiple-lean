module

public import LikelihoodTerms

/-! Measurability of the shared graph and Gaussian likelihoods. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω]


theorem mpost (P : Population ℓ) (d : Fin n → ℕ) {G : Ω → LocalTest n ℓ}
    (hg : ∀ x, Measurable (fun q : Ω × Loads n => G q.1 x q.2)) :
    Measurable (fun r => Pressure.postMean P d (G r)) :=
  Finset.measurable_fun_sum _ fun x _ => measurable_const.mul (hg x).lintegral_prod_right'

theorem mjoint (P Q : Population ℓ) {G : Ω → GraphTest n ℓ}
    (hg : ∀ g a x j, Measurable (fun q : (Ω × Loads n) × Loads n =>
      G q.1.1 g a x q.1.2 j q.2)) :
    Measurable (fun r => jointMean P Q (G r)) := by
  unfold jointMean graphMean doubleMean
  refine Finset.measurable_fun_sum _ fun g _ => measurable_const.mul ?_
  refine Finset.measurable_fun_sum _ fun a _ => measurable_const.mul ?_
  exact mpost P _ fun x => mpost Q _ fun j => hg g a x j

theorem mmassAt (P Q : Population ℓ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (H : ℝ) (hF : Valid F) :
    Measurable (Function.uncurry (massAt P Q U V H F)) := by
  apply mjoint P Q (G := fun q : E p × E p => integrated P Q U V H F q.1 q.2)
  intro g a x j
  exact ((mintegrand P Q hU hV H hF g a x j).comp
    (measurable_fst.fst.fst.prodMk
      ((measurable_fst.fst.snd.prodMk measurable_fst.snd).prodMk measurable_snd))).lintegral_prod_right'

theorem angle_density (P Q : Population ℓ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (H : ℝ) (hF : Valid F) (hp : 1 < p) :
    angleLaw P Q U V H F = volume.withDensity (angleDensity P Q U V H F) :=
  angular_density hp (mmassAt P Q hU hV H hF)

theorem mangleDensity (P Q : Population ℓ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (H : ℝ) (hF : Valid F) : Measurable (angleDensity P Q U V H F) :=
  mdensity (mmassAt P Q hU hV H hF)

end GraphClustering.Likelihood
end
