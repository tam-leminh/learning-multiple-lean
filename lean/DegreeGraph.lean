module

public import Degree

/-! The finite graph marginal of the HCSBM. A vertex type and an independent
fair sign determine all incident Bernoulli parameters. Only the strictly upper
triangle is sampled. The remaining entries have probability zero of being set. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Degree

abbrev Label (ℓ : ℕ) := Fin ℓ × Bool
abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Graph (n : ℕ) := Edge n → Bool

variable {ℓ n : ℕ}

def labelWeight (η : Param ℓ) (u : Label ℓ) : ℝ := η.1 u.1 / 2

def edgeRate (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (e : Edge n) : ℝ :=
  if e.1 < e.2 then
    η.2 (x e.1).1 * η.2 (x e.2).1 * (if (x e.1).2 = (x e.2).2 then 1+τ else 1-τ)
      / (mean η * n)
  else 0

def coin (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p

def degree (g : Graph n) (i : Fin n) : ℕ :=
  ∑ e : Edge n, if (e.1 = i ∨ e.2 = i) ∧ g e = true then 1 else 0

def freq (k : ℕ) (g : Graph n) : ℝ :=
  (∑ i, if degree g i = k then (1 : ℝ) else 0) / n

def edgeAvg (p : Edge n → ℝ) (F : Graph n → ℝ) : ℝ :=
  ∑ g : Graph n, (∏ e, coin (p e) (g e)) * F g

def graphAvg (η : Param ℓ) (τ : ℝ) (F : Graph n → ℝ) : ℝ :=
  ∑ x : Fin n → Label ℓ, (∏ i, labelWeight η (x i)) * edgeAvg (edgeRate η τ x) F

def histogram (ℓ : ℕ) (g : Graph n) : Fin (2*ℓ) → ℝ := fun k => freq k.val g

end GraphClustering.Degree
end
