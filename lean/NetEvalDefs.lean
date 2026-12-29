module

public import ProfilePositive

/-! Finite evaluation of (48) using the arithmetic replacement in Appendix N.
Degree sums run from zero through n−1. The integer precision J is left
free for evaluating individual posteriors. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}

def expApprox (n J : ℕ) (y : ℝ) : ℝ :=
  (1 - y / ((n^J : ℕ) : ℝ))^(n^J)

def approxPhi (n J : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  expApprox n J y * y^k / k.factorial

def approxMass (n J : ℕ) (η : Param ℓ) (k : ℕ) : ℝ :=
  ∑ i, η.1 i * approxPhi n J (η.2 i) k

def approxSizeMass (n J : ℕ) (η : Param ℓ) (k : ℕ) : ℝ :=
  k * approxMass n J η k / mean η

def approxPosterior (n J : ℕ) (η : Param ℓ) (k : ℕ) (i : Fin ℓ) : ℝ :=
  η.1 i * approxPhi n J (η.2 i) k / approxMass n J η k

def approxAvg (n J : ℕ) (η : Param ℓ) (v : Fin ℓ → ℝ) (k : ℕ) : ℝ :=
  ∑ i, approxPosterior n J η k i * v i

def vertex (n J : ℕ) (η : Param ℓ) (v : Fin ℓ → ℝ) : ℝ :=
  ∑ k ∈ range n, approxMass n J η k * approxAvg n J η v k ^ 2

def endpoint (n J : ℕ) (η : Param ℓ) (v : Fin ℓ → ℝ) : ℝ :=
  ∑ k ∈ range n, approxSizeMass n J η k * approxAvg n J η v k ^ 2

def energy (n J : ℕ) (η : Param ℓ) (e : Triple ℓ) : ℝ :=
  vertex n J η e.1 + mean η * e.2.2 ^ 2 * endpoint n J η e.2.1 ^ 2 /
    (1 - cg η * e.2.2 ^ 2)

def approx (n : ℕ) (η : Param ℓ) (e : Triple ℓ) : ℝ :=
  energy n 4 η e

end GraphClustering.NetEval
end
