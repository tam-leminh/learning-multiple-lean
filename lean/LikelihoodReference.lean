module

public import LikelihoodObservation

/-! A probability measure on all observations with zero likelihood at the nonsimple outcome. -/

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


abbrev Visible (n ℓ : ℕ) := Option (Graph n × Aux n ℓ)
instance (n ℓ : ℕ) : MeasurableSpace (Visible n ℓ) := ⊤
instance (n ℓ : ℕ) : MeasurableSingletonClass (Visible n ℓ) := ⟨fun _ => trivial⟩

abbrev Obs (n p ℓ : ℕ) := Visible n ℓ × Data n p

def weight (P : Population ℓ) (o : Visible n ℓ) : ℝ≥0∞ :=
  o.elim (ENNReal.ofReal (withRemainder P.η (n := n) none)) fun q =>
    ENNReal.ofReal (graphProb P.η q.1) * ENNReal.ofReal (auxiliary P.η q.1 q.2)

def base (P : Population ℓ) (n p : ℕ) : Measure (Obs n p ℓ) :=
  ∑ o, weight P o • (stdGaussian (Data n p)).map (fun Y => (o,Y))

def extend (l : Observable n p ℓ) (r : Obs n p ℓ) :=
  r.1.elim (0:ℝ≥0∞) fun q => l q.1 q.2 r.2

theorem weight_one [NeZero ℓ] (P : Population ℓ) (n : ℕ) :
    ∑ o : Visible n ℓ, weight P o = 1 := by
  obtain ⟨u,R,hu,hP,_⟩ := P.common_box P
  have hp := reference_prob hu hP n
  have hh := congrArg ENNReal.ofReal hp.2
  rw [ENNReal.ofReal_sum_of_nonneg (fun o _ => hp.1 o),ENNReal.ofReal_one,
    Fintype.sum_option] at hh
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  refine Eq.trans ?_ hh
  congr 1
  refine sum_congr rfl fun g _ => ?_
  simp only [weight,Option.elim,← mul_sum,auxiliary_sum P,mul_one]
  rfl

instance base_prob [NeZero ℓ] (P : Population ℓ) (n p : ℕ) :
    IsProbabilityMeasure (base P n p) := by
  constructor
  have hm (o : Visible n ℓ) : Measurable (fun Y : Data n p => (o,Y)) :=
    measurable_const.prodMk measurable_id
  simp only [base,sum_apply,smul_apply,smul_eq_mul,Measure.map_apply (hm _) MeasurableSet.univ,
    Set.preimage_univ,measure_univ,mul_one,weight_one]

theorem mextend {l : Observable n p ℓ} (hl : ∀ g a, Measurable (l g a)) :
    Measurable (extend l) := by
  apply measurable_from_prod_countable_right
  rintro (_ | ⟨g,a⟩)
  · exact measurable_const
  · exact hl g a

theorem base_int (P : Population ℓ) {l : Observable n p ℓ} (hl : ∀ g a, Measurable (l g a)) :
    (∫⁻ r, extend l r ∂base P n p) = reference P l := by
  have hm (o : Visible n ℓ) : Measurable (fun Y : Data n p => (o,Y)) :=
    measurable_const.prodMk measurable_id
  rw [base,lintegral_finsetSum_measure,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [lintegral_smul_measure,smul_eq_mul,lintegral_map (mextend hl) (hm _)]
  simp only [weight,extend,Option.elim,lintegral_zero,mul_zero,zero_add,reference,shared,graphMean,
    mul_assoc,mul_sum]

theorem base_product [NeZero ℓ] (P Q : Population ℓ) (hU : MeasurableSet U)
    (hV : MeasurableSet V) (H : ℝ) (hf : Good f) (hk : Good k) (hp : 1 < p) :
    (∫⁻ r, extend (L P U H f) r * extend (L Q V H k) r ∂base P n p) =
      ∫⁻ y, angleDensity P Q U V H (both f k) y := by
  rw [product_integral P Q hU hV H hf hk hp,← base_int P (l := fun g a Y => L P U H f g a Y * L Q V H k g a Y)
    (fun g a => (mL P hU H hf g a).mul (mL Q hV H hk g a))]
  refine lintegral_congr ?_
  rintro ⟨_ | ⟨g,a⟩,Y⟩ <;> simp [extend]

theorem base_same (h : Q.η = P.η) (n p : ℕ) : base Q n p = base P n p := by
  simp only [base,weight,h]

theorem base_observation [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (hU : MeasurableSet U) (H : ℝ) (hf : Good f)
    {u : Obs n p ℓ → ℝ≥0∞} (hu : Measurable u) :
    (∫⁻ r, extend (L P U H f) r * u r ∂base P n p) =
      ∫⁻ r, trueTest P U H (further f (fun g a Y => u (some (g,a),Y))) r ∂drawLaw P n p := by
  let k : Observable n p ℓ := fun g a Y => u (some (g,a),Y)
  have hk (g a) : Measurable (k g a) := hu.comp (measurable_const.prodMk measurable_id)
  rw [← observation_test s h hU H hf hk,← base_int P
    (l := fun g a Y => L P U H f g a Y * k g a Y)
    (fun g a => (mL P hU H hf g a).mul (hk g a))]
  refine lintegral_congr ?_
  rintro ⟨_ | ⟨g,a⟩,Y⟩ <;> simp [extend,k]

theorem base_mass [NeZero ℓ] (s : Large δ T K n) (h : Range P δ T)
    (hU : MeasurableSet U) (H : ℝ) (p : ℕ) :
    (∫⁻ r, extend (L P U H (p := p) 1) r ∂base P n p) = drawLaw P n p (event U H p) :=
  (base_int P (mL P hU H good_one)).trans (probability_retained s h hU H p)

end GraphClustering.Likelihood
end
