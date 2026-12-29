module

public import LikelihoodChoice

/-! The latent law at a fixed graph and its integral against the posterior weights. -/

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


abbrev Mark (n ℓ : ℕ) := Draw n ℓ × Loads n

def postLaw (P : Population ℓ) (d : Fin n → ℕ) : Measure (Mark n ℓ) :=
  ∑ x, ENNReal.ofReal (Pressure.postWeight P.η d x) •
    (loadingLaw P.b x).map (fun z => (x,z))

theorem post_int (P : Population ℓ) (d : Fin n → ℕ) {f : Mark n ℓ → ℝ≥0∞}
    (hf : Measurable f) :
    (∫⁻ r, f r ∂postLaw P d) = Pressure.postMean P d (fun x z => f (x,z)) := by
  rw [postLaw,lintegral_finsetSum_measure]
  refine sum_congr rfl fun x _ => ?_
  rw [lintegral_smul_measure,smul_eq_mul,lintegral_map hf (show Measurable (fun z : Loads n => (x,z)) from measurable_const.prodMk measurable_id)]

instance post_prob [NeZero ℓ] (P : Population ℓ) (d : Fin n → ℕ) :
    IsProbabilityMeasure (postLaw P d) := by
  obtain ⟨u,T₀,hu,hP,_⟩ := P.common_box P
  have he := post_int P d (measurable_const (a := (1 : ℝ≥0∞)))
  simp only [lintegral_const,one_mul,measure_univ,mul_one,Pressure.postMean] at he
  rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => Pressure.post_nonneg hu hP _ _),
    Pressure.post_sum hu hP,ENNReal.ofReal_one] at he
  exact ⟨he⟩

abbrev pairPost (P Q : Population ℓ) (d : Fin n → ℕ) :=
  (postLaw P d).prod (postLaw Q d)

theorem pairPost_int [NeZero ℓ] (P Q : Population ℓ) (d : Fin n → ℕ)
    {f : Mark n ℓ × Mark n ℓ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ s, f s ∂pairPost P Q d) =
      doubleMean P Q d (fun x z j t => f ((x,z),(j,t))) := by
  rw [pairPost,lintegral_prod _ hf.aemeasurable,post_int P d hf.lintegral_prod_right']
  unfold doubleMean
  congr 1
  ext x z
  exact post_int Q d (hf.comp (measurable_const.prodMk measurable_id))

def shared (P : Population ℓ) (f : Graph n → Aux n ℓ → ℝ≥0∞) :=
  graphMean P.η fun g => ∑ a, ENNReal.ofReal (auxiliary P.η g a) * f g a

theorem shared_swap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (P : Population ℓ)
    {f : Graph n → Aux n ℓ → Ω → ℝ≥0∞} (hf : ∀ g a, Measurable (f g a)) :
    (∫⁻ r, shared P (fun g a => f g a r) ∂μ) =
      shared P (fun g a => ∫⁻ r, f g a r ∂μ) := by
  unfold shared graphMean
  rw [lintegral_finsetSum]
  · refine sum_congr rfl fun g _ => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_finsetSum]
    · congr 1
      exact sum_congr rfl fun a _ => lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    · exact fun a _ => measurable_const.mul (hf g a)
  · exact fun g _ => measurable_const.mul
      (Finset.measurable_fun_sum _ fun a _ => measurable_const.mul (hf g a))

abbrev DrawPair (n p ℓ : ℕ) := (E p × E p) × (Mark n ℓ × Mark n ℓ) × Data n p

def packed (F : Test n p ℓ) (g : Graph n) (a : Aux n ℓ) (r : DrawPair n p ℓ) :=
  F g a r.2.1.1.1 r.2.1.2.1 (r.1,(r.2.1.1.2,r.2.1.2.2),r.2.2)

theorem mpacked (hF : Valid F) (g : Graph n) (a : Aux n ℓ) :
    Measurable (packed F g a) := by
  have hm : Measurable (fun u : (Draw n ℓ × Draw n ℓ) × Record n p =>
      F g a u.1.1 u.1.2 u.2) := measurable_from_prod_countable_right fun x => hF g a x.1 x.2
  exact hm.comp ((measurable_snd.fst.fst.fst.prodMk measurable_snd.fst.snd.fst).prodMk
    (measurable_fst.prodMk
      ((measurable_snd.fst.fst.snd.prodMk measurable_snd.fst.snd.snd).prodMk measurable_snd.snd)))

end GraphClustering.Likelihood
end
