module

public import LikelihoodSignal

/-! The absolute overlap between two sign vectors. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


abbrev Spins (n : ℕ) := Fin n → Bool

def dot (s t : Spins n) := ∑ i, bit (s i) * bit (t i)
def overlap (s t : Spins n) := |dot s t| / (n:ℝ)

theorem abs_dot_le (s t : Spins n) : |dot s t| ≤ n := by
  unfold dot
  simpa only [abs_mul,abs_bit,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    using abs_sum_le_sum_abs (fun i => bit (s i) * bit (t i)) univ

theorem overlap_nonneg (s t : Spins n) : 0 ≤ overlap s t := by unfold overlap; positivity

theorem overlap_le (s t : Spins n) : overlap s t ≤ 1 :=
  div_le_one_of_le₀ (abs_dot_le s t) (by positivity)

end GraphClustering.Recovery
end
