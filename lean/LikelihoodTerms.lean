module

public import LikelihoodSignal

/-! The two restricted likelihoods share a graph, auxiliary draws and a feature matrix. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}


abbrev Record (n p : ℕ) := (E p × E p) × (Loads n × Loads n) × Data n p
abbrev Test (n p ℓ : ℕ) := Graph n → Aux n ℓ → Draw n ℓ → Draw n ℓ → Record n p → ℝ≥0∞
def Valid (F : Test n p ℓ) := ∀ g a x j, Measurable (F g a x j)

def Keep (U : Set (Vertex n ℓ)) (H : ℝ) (g : Graph n) (a : Aux n ℓ) (w : E p)
    (x : Draw n ℓ) (z : Loads n) : Prop := Three.Radial H w ∧ ((x,g,a),z) ∈ U

def term (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ)
    (g : Graph n) (a : Aux n ℓ) (w : E p) (x : Draw n ℓ) (z : Loads n) (Y : Data n p) :=
  if Keep U H g a w x z then graphMult P g x * likelihood (signal P w x z) Y else 0

def integrand (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ) (F : Test n p ℓ)
    (g : Graph n) (a : Aux n ℓ) (x j : Draw n ℓ) (r : Record n p) :=
  term P U H g a r.1.1 x r.2.1.1 r.2.2 * term Q V H g a r.1.2 j r.2.1.2 r.2.2 *
    F g a x j r

def integrated (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ) (F : Test n p ℓ)
    (w v : E p) : GraphTest n ℓ :=
  fun g a x z j t => ∫⁻ Y, integrand P Q U V H F g a x j ((w,v),(z,t),Y)
    ∂stdGaussian (Data n p)

def massAt (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ) (F : Test n p ℓ) : Weight p :=
  fun w v => jointMean P Q (integrated P Q U V H F w v)

def angleLaw (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ) (F : Test n p ℓ) :=
  angularLaw (massAt P Q U V H F)

def angleDensity (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ) (F : Test n p ℓ) :=
  density (massAt P Q U V H F)

variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}
variable {Ω : Type} [MeasurableSpace Ω] {f : Ω → E p} {Z : Ω → Loads n} {Y : Ω → Data n p}


theorem mradial (hf : Measurable f) (H : ℝ) :
    MeasurableSet {r | Three.Radial H (f r)} := by
  simp only [Three.Radial,← Real.norm_eq_abs]
  exact measurableSet_le ((hf.norm.pow_const 2).sub measurable_const).norm measurable_const

theorem mkeep (hU : MeasurableSet U) (H : ℝ) (g : Graph n) (a : Aux n ℓ) (x : Draw n ℓ)
    (hf : Measurable f) (hz : Measurable Z) :
    MeasurableSet {r | Keep U H g a (f r) x (Z r)} :=
  (mradial hf H).inter (((measurable_const (a := (x,g,a))).prodMk hz) hU)

theorem mterm (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ)
    (g : Graph n) (a : Aux n ℓ) (x : Draw n ℓ)
    (hf : Measurable f) (hz : Measurable Z) (hy : Measurable Y) :
    Measurable (fun r => term P U H g a (f r) x (Z r) (Y r)) :=
  Measurable.ite (mkeep hU H g a x hf hz)
    (measurable_const.mul (mlike (msignal P x hf hz) hy)) measurable_const

theorem mintegrand (P Q : Population ℓ) (hU : MeasurableSet U) (hV : MeasurableSet V)
    (H : ℝ) (hF : Valid F) : Valid (integrand P Q U V H F) := by
  intro g a x j
  exact ((mterm P hU H g a x measurable_fst.fst measurable_snd.fst.fst measurable_snd.snd).mul
    (mterm Q hV H g a j measurable_fst.snd measurable_snd.fst.snd measurable_snd.snd)).mul
    (hF g a x j)

end GraphClustering.Likelihood
end
