module

public import PathRawBits
public import NetEvalPosterior

/-! Posterior rows from real weights and rates, with no precomputed
exponentials. One array of finite words is shared across candidates. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformWalk.Rate
open Degree GraphSample NetEval
variable {ℓ n j : ℕ} {δ R : ℝ} {η : Param ℓ}

def row (n j : ℕ) (η : Param ℓ) (k : ℕ) (i : Fin ℓ) :=
  η.1 i * approxPhi n j (η.2 i) k / approxMass n j η k

variable [NeZero ℓ]

def draw (η : Param ℓ) (g : Graph n) (z : Path.Raw.Words n j) (i : Fin n) :=
  sample (row n j η (degree g i)) (BitPosterior.point (z i))

theorem row_pos (hδ : 0 < δ) (hη : InBox δ R η) (hR : R < (n:ℝ)) (hj : 0 < j)
    (k : ℕ) (i : Fin ℓ) : 0 < row n j η k i :=
  (approxPosterior_bounds hδ hη hR hj k i).1

theorem row_sum (hδ : 0 < δ) (hη : InBox δ R η) (hR : R < (n:ℝ)) (hj : 0 < j)
    (k : ℕ) : ∑ i, row n j η k i = 1 :=
  approxPosterior_sum hδ hη hR hj k

theorem row_error (hδ : 0 < δ) (hη : InBox δ R η) (hR : R < (n:ℝ)) (hj : 0 < j)
    (k : ℕ) (i : Fin ℓ) :
    |row n j η k i - posterior η k i| ≤ R^2 / (n:ℝ)^j :=
  approxPosterior_error hδ hη hR hj k i

end GraphClustering.UniformWalk.Rate
end
