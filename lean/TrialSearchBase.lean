module

public import TrialRaw
public import TrialScale
public import TrialGrid
public import ShortSearchOutput
public import GraphApproxInput

/-! The observable search on a single network, with trials ordered by level. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open Degree Inference LocalLaw



variable {ℓ n p R : ℕ} [NeZero ℓ]

def order (ℓ n : ℕ) : List (Slot ℓ n) :=
  (List.finRange (n+1)).flatMap fun i =>
    (Uniform.Ordered.items (CandidateNet.Index ℓ n)).map (fun j => (i,j))

def scan (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (g : Graph n) (J : Fin n → Fin ℓ) (colors : GraphApprox.Colors n B₂ R)
    (Y : Angular.Data n p) (z : TrialRandom ℓ n p) (j : Slot ℓ n) : Prop :=
  let ξ := CandidateNet.fit F g
  let e := candidate ξ j.2
  let A := GraphApprox.rawMatrix F B₂ colors g J e
  let H := Path.normalized A
  let σ := level Λ j.1
  keep F B₁ ξ j.2 ∧ 1/2 ≤ Path.Z A ∧ (H^4).trace ≤ K*n ∧
    accepts t r (Replicate.operator H) (z.2 j) (attenuated σ Y z.1)

def winner (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (g : Graph n) (J : Fin n → Fin ℓ) (colors : GraphApprox.Colors n B₂ R)
    (Y : Angular.Data n p) (z : TrialRandom ℓ n p) : Option (Slot ℓ n) :=
  (order ℓ n).find? fun j => decide (scan F B₁ B₂ K Λ r t g J colors Y z j)

def report (F : Classes ℓ) (g : Graph n) (j : Option (Slot ℓ n)) : ℝ :=
  let ξ := CandidateNet.fit F g
  ShortSearch.clip (j.elim 0 fun i => Degree.covariance ξ (candidate ξ i.2))

variable {k : ℕ}

def pick (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (y : View ℓ n p k B₂) : Option (Slot ℓ n) :=
  winner F B₁ B₂ K Λ r t y.1.1 y.1.2 (Path.Color.bitDraws y.2.1) y.2.2.1 y.2.2.2

def estimator (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (Y : Raw n p) (z : Seed ℓ n p k B₂) : ℝ :=
  report F (Y.1 0) (pick F B₁ B₂ K Λ r t (complete F (Y,z)))

end GraphClustering.TrialSearch
end
