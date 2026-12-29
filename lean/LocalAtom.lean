module

public import LocalBase
public import ProfileResult

@[expose] public section
noncomputable section
open Finset MeasureTheory GraphClustering.Degree
open scoped Classical

namespace GraphClustering.LocalLaw

abbrev Atom := Σ j : ℕ, Fin (j+1) → ℕ

variable {ℓ n : ℕ}

def sign (i : Label ℓ) : ℝ := if i.2 then 1 else -1

def endpoint (e : Triple ℓ) (j : ℕ) (x : Fin (j+1) → Label ℓ) : ℝ :=
  if j = 0 then e.1 (x 0).1 else
    sign (x 0) * sign (x (Fin.last j)) * e.2.1 (x 0).1 * e.2.1 (x (Fin.last j)).1

def atomMass (η : Param ℓ) (τ : ℝ) (a : Atom) : ℝ :=
  ∑ x, limitMass η τ (line a.1) a.2 x

def atomSignal (η : Param ℓ) (e : Triple ℓ) (a : Atom) : ℝ :=
  ∑ x, limitMass η e.2.2 (line a.1) a.2 x * endpoint e a.1 x

def response (η : Param ℓ) (e : Triple ℓ) (a : Atom) : ℝ :=
  if a.1 = 0 then avg η e.1 (a.2 0) else
    e.2.2 ^ a.1 * avg η e.2.1 (a.2 0 + 1) * avg η e.2.1 (a.2 (Fin.last a.1) + 1)

def weight (η : Param ℓ) (e : Triple ℓ) (a : Atom) : ℝ := response η e a / rawNorm η e

abbrev Place (a : Atom) (n : ℕ) := Fin (a.1+1) ↪ Fin n

def hit (a : Atom) (f : Place a n) (g : Graph n) : ℝ :=
  if occurs (line a.1) a.2 f g then 1 else 0

def countStat (a : Atom) (g : Graph n) : ℝ := (∑ f : Place a n, hit a f g) / n

def signedRoot (v : PairTest.Vertex n ℓ) (i : Fin n) : ℝ :=
  sign (v.1.1 i) * Real.sqrt (v.2 i)

def signalStat (a : Atom) (v : PairTest.Vertex n ℓ) : ℝ :=
  (∑ f : Place a n, hit a f v.1.2.1 * signedRoot v (f 0) *
    signedRoot v (f (Fin.last a.1))) / n

def Moments (η : Param ℓ) (e : Triple ℓ) (b : Fin ℓ → Measure ℝ) : Prop :=
  (∀ i, ∀ᵐ t ∂b i, t ∈ Set.Icc (0:ℝ) 2) ∧
  (∀ i, (∫ t, t ∂b i) = e.1 i) ∧ (∀ i, (∫ t, Real.sqrt t ∂b i) = e.2.1 i) ∧
  (∑ i, η.1 i * e.1 i) = 1

def Converges {X : ℕ → Type} [∀ n, MeasurableSpace (X n)]
    (μ : ∀ n, Measure (X n)) (F : ∀ n, X n → ℝ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Filter.Tendsto (fun n => (μ n).real {v | ε < |F n v - r|})
    Filter.atTop (nhds 0)

end GraphClustering.LocalLaw
end
