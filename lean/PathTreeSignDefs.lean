module

public import PathEndpointPath
public import PathSign

/-! Averaging the centered products of a simple path, Appendix N (45). -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Tree

variable {j : ℕ}

abbrev EdgeAt (j : ℕ) := ↥(line j)
abbrev Signs (j : ℕ) := Fin (j+1) → Bool
abbrev Flags (j : ℕ) := EdgeAt j → Bool

def factor (trace : Bool) (p τ s : ℝ) (a : Bool) :=
  coin (p * (1 + τ*s)) a * (if trace then (bit a - p)^2 else s * (bit a - p))

def sign (z : Signs j) (e : EdgeAt j) :=
  vertexSign (z e.val.1) * vertexSign (z e.val.2)

def weight (trace : Bool) (p : EdgeAt j → ℝ) (τ : ℝ) (z : Signs j) (b : Flags j) :=
  ∏ e, factor trace (p e) τ (sign z e) (b e)

def avg (trace : Bool) (p : EdgeAt j → ℝ) (τ : ℝ) (T : Signs j → Flags j → ℝ) :=
  (∑ z, ∑ b, weight trace p τ z b * T z b) / (2:ℝ)^(j+1)

end GraphClustering.Path.Tree
end

