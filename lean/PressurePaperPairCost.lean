module

public import PressurePaperPairProducts
public import PressurePaperUniform
public import PressurePaperTail
public import PressurePaperMixture

/-! Uniform constants for the histogram estimate. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Paper

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

def numeratorCost (δ ω₀ : ℝ) := uniformCost * binCost (mixtureProb δ ω₀)

def coreCost (δ K ω₀ : ℝ) := numeratorCost δ ω₀ * (exp 1 ^ 4 * exp (4*K^2/(1-ω₀)))

def histCost (δ K ω₀ ω : ℝ) (l : ℕ) :=
  if |ω| ≤ ω₀ then coreCost δ K ω₀ else exp ((7+2*K)*√l)

theorem numeratorCost_pos (hd : 0 < δ) (h0 : ω₀ < 1) : 0 < numeratorCost δ ω₀ :=
  mul_pos uniformCost_pos (binCost_pos (mixtureProb_pos hd h0))

theorem coreCost_pos (K : ℝ) (hd : 0 < δ) (h0 : ω₀ < 1) : 0 < coreCost δ K ω₀ :=
  mul_pos (numeratorCost_pos hd h0) (by positivity)

theorem histCost_pos (K ω : ℝ) (l : ℕ) (hd : 0 < δ) (h0 : ω₀ < 1) :
    0 < histCost δ K ω₀ ω l := by
  unfold histCost
  split
  · exact coreCost_pos _ hd h0
  · exact exp_pos _

/-- Central histogram probability by conditioning on the uniform pairs, applying the
Stirling maximum bound to their histogram, and summing the binomial tail. -/
theorem numerator (m : ℕ) (N : State Color) (h0 : ω₀ < 1) (hw : |ω| ≤ ω₀)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ ω z) :
    totalMass m (Original.law τ σ (z/ρ)) N ≤ numeratorCost δ ω₀ / (√(2*(m:ℝ)+1))^3 := by
  have hp := mixtureProb_pos hd h0
  have hp' := mixtureProb_lt δ ω₀
  have hu := mixture_bound m N hp hp' (tilted_total (by rwa [he] : 0 < τ*σ))
    (law_lower h0 hw hd ht hs hr hr' he hc) uniformCost_pos uniform_atom_le
  rw [numeratorCost,mul_div_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left (bin_le m hp hp'.le) uniformCost_pos.le)

end GraphClustering.PairCount.Paper
end
