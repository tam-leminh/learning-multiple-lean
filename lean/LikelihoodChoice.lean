module

public import LikelihoodDensity

/-! Uniform tolerances and a size threshold for the restriction in Lemma 25. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {ε : ℝ} {A : Set (Vertex n ℓ)}


def radius (ε : ℝ) := Three.margin (ε/3)
def tolerance (δ T ε : ℝ) := 1 + 18*|Empirical.cost (Reference.cap δ T)|/ε

theorem radius_pos (he : 0 < ε) (he' : ε < 1) : 0 < radius ε :=
  Three.margin_positive (by positivity) (by linarith)

theorem tolerance_pos (δ T : ℝ) (he : 0 < ε) : 0 < tolerance δ T ε := by
  unfold tolerance
  positivity

theorem tolerance_le (δ T : ℝ) (he : 0 < ε) :
    6 * (Empirical.cost (Reference.cap δ T) / tolerance δ T ε) ≤ ε / 3 := by
  rw [← mul_div_assoc,div_le_iff₀ (tolerance_pos _ _ he)]
  let q := Empirical.cost (Reference.cap δ T)
  change 6*q ≤ ε/3*(1+18*|q|/ε)
  field_simp
  linarith [le_abs_self q]

theorem eventually_size (hd : 0 < δ) (ht : 0 < T) (hb : 1 ≤ b) (hk : 0 < K) (hh : 0 < H) :
    ∀ᶠ n : ℕ in atTop, ∀ p, Side n p b → Size δ T K b H n p := by
  filter_upwards [eventually_large hd ht hk,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b*(3+H^2)))] with n hs hn
  intro p h
  have hp : 3+H^2 ≤ p := le_of_mul_le_mul_left (hn.trans h.aspect) (zero_lt_one.trans_le hb)
  have hn' : 3+H^2 ≤ n := (le_mul_of_one_le_left (by positivity) hb).trans hn
  refine ⟨hs,h,hb,?_,hh,?_,?_⟩
  · exact_mod_cast (show (3:ℝ) ≤ p by nlinarith)
  · exact (le_sqrt hh.le (by positivity)).mpr (by linarith)
  · exact (le_sqrt hh.le (by positivity)).mpr (by linarith)

theorem radial_error (he : 0 < ε) (he' : ε < 1) (hp : 0 < p) (hr : radius ε ≤ √p) :
    stdGaussian (E p) {w | ¬ Three.Radial (radius ε) w} ≤ ENNReal.ofReal (ε/3) := by
  have hh := Three.deviation_tail univ hp (radius_pos he he') hr
  refine le_trans (measure_mono ?_) (hh.trans ?_)
  · intro w hw
    change radius ε * √p ≤ |Three.deviation univ w|
    rw [← Three.norm_dev]
    exact le_of_not_ge hw
  · rw [← Three.margin_cost (by positivity : 0 < ε/3) (by linarith)]
    exact mul_le_mul_left (by norm_num : (2:ℝ≥0∞) ≤ 8) _

def initial [NeZero ℓ] (h : Range P δ T) (K : ℝ) (A : Set (Vertex n ℓ)) :=
  A ∩ {v | empirical h K v}

def drawLaw (P : Population ℓ) (n p : ℕ) :=
  (stdGaussian (E p)).prod (Empirical.law P n)

def event (U : Set (Vertex n ℓ)) (H : ℝ) (p : ℕ) : Set (E p × Vertex n ℓ) :=
  {w | Three.Radial H w} ×ˢ U

theorem mevent (hU : MeasurableSet U) (H : ℝ) (p : ℕ) :
    MeasurableSet (event U H p) := (mradial measurable_id H).prod hU

theorem restricted_initial [NeZero ℓ] (h : Range P δ T) (K : ℝ) (ha : MeasurableSet A) :
    Restricted h K (initial h K A) :=
  ⟨ha.inter (empirical_measurable h K),fun _ hv => hv.2⟩

theorem initial_error [NeZero ℓ] (he : 0 < ε) (h : Range P δ T)
    (s : Large δ T (tolerance δ T ε) n)
    (ha : Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/3)) :
    Empirical.law P n (initial h (tolerance δ T ε) A)ᶜ ≤
      ENNReal.ofReal (ε/3) + ENNReal.ofReal (ε/3) := by
  rw [initial,Set.compl_inter]
  exact (measure_union_le _ _).trans (add_le_add ha
    ((s.probability h).trans (ENNReal.ofReal_le_ofReal (tolerance_le _ _ he))))

theorem Size.prob [NeZero ℓ] (s : Size δ T K b H n p) (h : Range P δ T) :
    IsProbabilityMeasure (drawLaw P n p) := by
  let := (s.rows.regime h).prob
  unfold drawLaw
  infer_instance

theorem event_prob [NeZero ℓ] (he : 0 < ε) (he' : ε < 1)
    (s : Size δ T (tolerance δ T ε) b (radius ε) n p) (h : Range P δ T)
    (hma : MeasurableSet A) (ha : Empirical.law P n Aᶜ ≤ ENNReal.ofReal (ε/3)) :
    ENNReal.ofReal (1-ε) ≤ drawLaw P n p
      (event (initial h (tolerance δ T ε) A) (radius ε) p) := by
  let := (s.rows.regime h).prob
  let := s.prob h
  let U := initial h (tolerance δ T ε) A
  let B := {w : E p | Three.Radial (radius ε) w}
  have heq : (event U (radius ε) p)ᶜ ⊆ Bᶜ ×ˢ Set.univ ∪ Set.univ ×ˢ Uᶜ := by
    rintro ⟨w,v⟩ hw
    by_cases hu : v ∈ U
    · exact Or.inl ⟨fun hb => hw ⟨hb,hu⟩,Set.mem_univ _⟩
    · exact Or.inr ⟨Set.mem_univ _,hu⟩
  have hu : drawLaw P n p (event U (radius ε) p)ᶜ ≤ ENNReal.ofReal ε := by
    refine (measure_mono heq).trans ((measure_union_le _ _).trans ?_)
    rw [drawLaw,Measure.prod_prod,Measure.prod_prod,measure_univ,measure_univ,mul_one,one_mul]
    refine (add_le_add (radial_error he he' s.radial.hp s.radial.cols)
      (initial_error he h s.rows ha)).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [prob_compl_eq_one_sub (mevent (restricted_initial h _ hma).measurable _ _),
    tsub_le_iff_right] at hu
  rw [ENNReal.ofReal_sub _ he.le,ENNReal.ofReal_one,tsub_le_iff_left]
  exact hu

end GraphClustering.Likelihood
end
