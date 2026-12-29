module

public import PathWalkDeltaBounds
public import PathWalkDeltaLocal
public import PathWalkPoly

/-! The raw statistic and all deletion coefficients satisfy the locality,
measurability and support conditions for the polynomial estimates. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset

variable {j n ℓ D L : ℕ} {t₀ G : ℝ}

theorem delta_controlled (opened : Bool) (r : Basis.Word (j+1) D L)
    (i : Fin n) (a : Mask (j+1)) :
    Controlled (ℓ := ℓ) (some i) a 4 (fun p => delta opened r p i a) where
  measurable p := delta_measurable opened r p i a
  bounded p := delta_abs_le opened r p i a
  locality p := delta_local opened r p i a
  support p h x g u := delta_zero opened r p i a x g u h

theorem Wraw_controlled (opened : Bool) (e : Fin (j+1) → Candidate)
    (he : ∀ k, Basis.Bounded t₀ G (e k)) :
    Controlled (n := n) (ℓ := ℓ) (L := L) none ∅
      (2 * (max 1 (max G (G^2)))^(j+1)) (Wraw opened e) where
  measurable p := Wraw_measurable opened e p
  bounded p x g u hu := Wraw_abs_le opened e p x g u hu he
  locality p := Wraw_local opened e p
  support p h x g u := Wraw_zero opened e p x g u h

end GraphClustering.Path.Walk
end
