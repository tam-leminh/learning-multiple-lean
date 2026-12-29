module

public import UniformSweep
public import TrialSearchBase

/-! Executable common enumeration. The trial pass adds the outer level loop. -/

@[expose] public section
namespace GraphClustering.Uniform

def indices (ℓ n : ℕ) : List (CandidateNet.Index ℓ n) :=
  Ordered.items (CandidateNet.Index ℓ n)

def trials (ℓ n : ℕ) : List (TrialSearch.Slot ℓ n) :=
  (List.finRange (n+1)).flatMap fun i => (indices ℓ n).map fun j => (i,j)

theorem indices_mesh (ℓ n : ℕ) : indices ℓ n = CandidateNet.Work.mesh ℓ n := rfl

theorem trials_order (ℓ n : ℕ) : trials ℓ n = TrialSearch.order ℓ n := rfl

theorem indices_complete (ℓ n : ℕ) : (indices ℓ n).Nodup ∧
    (∀ i, i ∈ indices ℓ n) ∧ (indices ℓ n).length = CandidateNet.Work.meshSize ℓ n :=
  ⟨Ordered.nodup _,Ordered.mem,CandidateNet.Work.mesh_length ℓ n⟩

theorem trials_count (ℓ n : ℕ) :
    (trials ℓ n).length = (n+1) * CandidateNet.Work.meshSize ℓ n := by
  simp [trials,List.length_flatMap,(indices_complete ℓ n).2.2]

end GraphClustering.Uniform
