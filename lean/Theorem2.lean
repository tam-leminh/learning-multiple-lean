module

public import GraphProject

/-! The sharp number of networks for estimating covariance on the recovery boundary. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphSample GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering


variable {ℓ m : ℕ}

/-- Theorem 2(i). The same rule works for all tolerances and aspect bounds. -/
theorem theorem2_i (F : Classes ℓ) (g : Given) (hm : 2 * dimension ℓ g ≤ m) :
    ∃ f : Rule m, Uniform F g f 1 := by
  obtain ⟨f,hf⟩ := curve_rule F g hm
  exact ⟨f,hf.uniform⟩

/-- Theorem 2. Both conclusions use only the observed graphs and feature matrices.
A single prior works for all sample counts below the threshold, including zero. -/
theorem theorem2 (F : Classes ℓ) (g : Given) :
    (∀ m : ℕ, 2 * dimension ℓ g ≤ m → ∃ f : Rule m, Uniform F g f 1) ∧
    ∃ (i j : Fin ℓ) (z : Point i j g) (r : ℝ) (P : Population ℓ)
      (θ : Point i j g → Population ℓ),
      0 < r ∧ IsProbabilityMeasure (uniform z r) ∧
      (∀ x, θ x ∈ F.atLevel 1 ∧ Shared P g (F.lower P.η) (F.upper P.η) (θ x)) ∧
      ObservableFailure g (uniform z r) θ := by
  obtain ⟨i,j,z,r,P,θ,hr,hm,hθ,hn⟩ := theorem2_ii F g
  exact ⟨fun _ h => theorem2_i F g h,i,j,z,r,P,θ,hr,hm,hθ,
    observable (F := F) (fun x => (hθ x).1) hn⟩

end GraphClustering
end
