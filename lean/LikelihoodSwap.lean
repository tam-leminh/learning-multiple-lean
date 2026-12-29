module

public import LikelihoodLatent

/-! Integrating the observation last or first under a fixed graph and shared auxiliary sample. -/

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


def latentPair (P Q : Population ℓ) (F : Test n p ℓ) (g : Graph n) (a : Aux n ℓ)
    (r : E p × E p) :=
  ∫⁻ s, ∫⁻ Y, packed F g a (r,s,Y) ∂stdGaussian (Data n p) ∂pairPost P Q (degree g)

theorem mlatentPair [NeZero ℓ] (P Q : Population ℓ) (hF : Valid F)
    (g : Graph n) (a : Aux n ℓ) : Measurable (latentPair P Q F g a) := by
  have hm : Measurable (fun x : ((E p × E p) × Mark n ℓ × Mark n ℓ) × Data n p =>
      packed F g a (x.1.1,x.1.2,x.2)) :=
    (mpacked hF g a).comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  exact hm.lintegral_prod_right'.lintegral_prod_right'

theorem massAt_packed [NeZero ℓ] (P Q : Population ℓ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (H : ℝ) (hF : Valid F) (r : E p × E p) :
    massAt P Q U V H F r.1 r.2 =
      shared P fun g a => latentPair P Q (integrand P Q U V H F) g a r := by
  unfold massAt jointMean shared graphMean
  refine sum_congr rfl fun g _ => congrArg (_ * ·) (sum_congr rfl fun a _ => ?_)
  apply congrArg (_ * ·)
  have hm := mpacked (mintegrand P Q hU hV H hF) g a
  exact (pairPost_int P Q (degree g)
    (hm.comp (measurable_const (a := r) |>.prodMk measurable_id)).lintegral_prod_right').symm

def atData (P Q : Population ℓ) (F : Test n p ℓ) (g : Graph n) (a : Aux n ℓ)
    (Y : Data n p) :=
  ∫⁻ r, ∫⁻ s, packed F g a (r,s,Y) ∂pairPost P Q (degree g) ∂pairLaw p

theorem mass_integral [NeZero ℓ] (P Q : Population ℓ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (H : ℝ) (hF : Valid F) (hp : 1 < p) :
    (∫⁻ y, angleDensity P Q U V H F y) =
      shared P fun g a => ∫⁻ Y, atData P Q (integrand P Q U V H F) g a Y
        ∂stdGaussian (Data n p) := by
  have hi := mintegrand P Q hU hV H hF
  rw [angleDensity,← density_int hp (mmassAt P Q hU hV H hF)]
  simp_rw [massAt_packed P Q hU hV H hF]
  rw [shared_swap _ P (mlatentPair P Q hi)]
  exact congrArg (shared P) (funext fun g => funext fun a =>
    Three.triple_swap _ _ _ _ (mpacked hi g a))

end GraphClustering.Likelihood
end
