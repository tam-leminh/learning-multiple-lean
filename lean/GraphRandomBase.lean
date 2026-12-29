module

public import PathColorCircuitResult
public import GraphApproxRetain
public import GraphBitPosterior

/-! Fair color bits and their uniform law. Restrict graphs only in the analysis of the approximation. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphApprox GraphClustering.Path.Color
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphRandom

variable {ℓ n m p k j : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {B₁ B₂ δ A D b α R K C l t : ℝ} {g : Cube.Given} {levels : ℕ → ℝ}
variable {S : CandidateNet.Setup F B₁}


abbrev Code (n : ℕ) (B₂ : ℝ) (k : ℕ) :=
  Bits n (Path.Basis.walkCutoff n B₂) (n^k) n

abbrev Codes (m n : ℕ) (B₂ : ℝ) (k : ℕ) := Fin m → Code n B₂ k

def one (n : ℕ) (B₂ : ℝ) (k : ℕ) : Measure (Code n B₂ k) := uniformOn Set.univ

instance one_prob (n : ℕ) (B₂ : ℝ) (k : ℕ) : IsProbabilityMeasure (one n B₂ k) :=
  isProbabilityMeasure_uniformOn (Set.finite_univ) Set.univ_nonempty

def codes (m n : ℕ) (B₂ : ℝ) (k : ℕ) : Measure (Codes m n B₂ k) :=
  iid m (one n B₂ k)

instance codes_prob (m n : ℕ) (B₂ : ℝ) (k : ℕ) : IsProbabilityMeasure (codes m n B₂ k) := by
  unfold codes
  infer_instance

def colors (z : Codes m n B₂ k) : Fin m → Colors n B₂ (n^k) := fun i => bitDraws (z i)

theorem fair_avg {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (s : Set Ω) : (uniformOn Set.univ).real s = avg (fun z => if z ∈ s then 1 else 0) := by
  rw [measureReal_def,uniformOn_univ,Measure.count_apply_finite s (Set.toFinite s),
    ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_natCast,Path.Color.avg,Finset.sum_boole]
  congr 3
  ext
  simp

def refused (L : ℕ) (A D : ℝ) : Set (Graph n) :=
  {x | ¬ Path.Upper x ∨ bad L A D x}

omit [NeZero ℓ] in
theorem refused_avg (L : ℕ) (A D : ℝ) (η : Param ℓ) (τ : ℝ) :
    graphAvg η τ ((refused (n := n) L A D).indicator fun _ => 1) =
      graphAvg η τ (fun x : Graph n => if bad L A D x then 1 else 0) := by
  unfold graphAvg edgeAvg
  refine sum_congr rfl fun x _ => congrArg (_ * ·) (sum_congr rfl fun G _ => ?_)
  by_cases he : ∏ i, coin (edgeRate η τ x i) (G i) = 0
  · simp [he]
  have hu := Path.graph_support η τ x G he
  simp [refused,Set.indicator_apply,hu]

end GraphClustering.GraphRandom
end
