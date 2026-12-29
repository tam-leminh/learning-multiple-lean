module

public import GraphBitPosterior

/-! Variable posterior word precision for a prescribed polynomial failure probability. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Raw

variable {n ℓ j : ℕ} [NeZero ℓ]


/-- One independent word for each vertex. Increasing j refines the
posterior grid while preserving polynomial size for every fixed j. -/
abbrev Words (n j : ℕ) := Fin n → BitPosterior.Word (n^j)

def wordLaw (n j : ℕ) : Measure (Words n j) := iid n (BitPosterior.words (n^j))

instance (n j : ℕ) : IsProbabilityMeasure (wordLaw n j) := by
  unfold wordLaw iid
  infer_instance

abbrev Point (n ℓ : ℕ) := (Fin n → Label ℓ) × Graph n × (Fin n → ℝ)

def forgetVertex (v : Vertex n ℓ) : Point n ℓ := (v.1.1,v.1.2.1,v.2)

def rawLaw (P : Population ℓ) (n : ℕ) : Measure (Point n ℓ) :=
  (vertexLaw n P.η P.τ P.b).map forgetVertex

def indices (η : Param ℓ) (g : Graph n) (u : Seed n) (i : Fin n) :=
  sample (posterior η (Degree.degree g i)) (u i)

def drawBits (η : Param ℓ) (g : Graph n) (z : Words n j) :=
  indices η g (fun i => BitPosterior.point (z i))

def augment (θ : Graph n → Param ℓ) (x : Point n ℓ × Seed n) : Vertex n ℓ :=
  ((x.1.1,x.1.2.1,indices (θ x.1.2.1) x.1.2.1 x.2),x.1.2.2)

def generate (θ : Graph n → Param ℓ) (x : Point n ℓ × Words n j) : Vertex n ℓ :=
  ((x.1.1,x.1.2.1,drawBits (θ x.1.2.1) x.1.2.1 x.2),x.1.2.2)

end GraphClustering.Path.Raw
end
