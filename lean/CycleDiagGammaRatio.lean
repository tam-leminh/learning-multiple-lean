module

public import CycleDiagGammaBase

/-! Explicit multiplicities for the two distinguished pairs in (66). -/

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Finset Marked
open scoped Classical

variable {M : ℕ} {k : Fin 4 → Order M}

/-- Number of slots on trace i whose partners are on trace j. -/
def pairMultiplicity (f : Pts k → Pts k) (i j : Fin 4) : ℕ :=
  (univ.filter fun y => (f ⟨i,y⟩).1 = j).card

private theorem destination {a : Pts k} {i : Fin 4} (h : a.1 = i) :
    ∃ y, a = ⟨i,y⟩ := by
  subst i
  exact ⟨a.2,rfl⟩

private def pick4 (y₀ : Slot (k 0).val) (y₁ : Slot (k 1).val)
    (y₂ : Slot (k 2).val) (y₃ : Slot (k 3).val) : Pick k :=
  Fin.cons y₀ (Fin.cons y₁ (Fin.cons y₂ (Fin.cons y₃ (fun i => Fin.elim0 i))))

theorem choices_eq {f : Pts k → Pts k} (hi : Function.Involutive f) :
    choices f = pairMultiplicity f 0 1 * pairMultiplicity f 2 3 := by
  rw [choices, pairMultiplicity, pairMultiplicity, ← card_product]
  refine card_bij (fun x _ => (x 0, x 2)) ?_ ?_ ?_
  · intro x hx
    have h := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Sigma.fst (h 0)⟩,
      mem_filter.mpr ⟨mem_univ _, congrArg Sigma.fst (h 2)⟩⟩
  · exact fun _ hx _ hy => choice_inj f hx hy
  · rintro ⟨y₀,y₂⟩ hy
    obtain ⟨ha,hb⟩ := mem_product.mp hy
    obtain ⟨y₁,h₀⟩ := destination (mem_filter.mp ha).2
    obtain ⟨y₃,h₂⟩ := destination (mem_filter.mp hb).2
    refine ⟨pick4 (k := k) y₀ y₁ y₂ y₃, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    intro i
    fin_cases i
    · exact h₀
    · exact (congrArg f h₀.symm).trans (hi _)
    · exact h₂
    · exact (congrArg f h₂.symm).trans (hi _)

/-- The paper's n₁₂ n₃₄ / (r₁ r₃), with zero-based trace labels. -/
theorem gammaWeight_eq {f : Pts k → Pts k} (hf : Full f) (hc : ¬Shared block f) :
    gammaWeight k f =
      (pairMultiplicity f 0 1 : ℝ) * pairMultiplicity f 2 3 /
        ((2 * ((k 0).val : ℝ)) * (2 * ((k 2).val : ℝ))) := by
  rw [gammaWeight, ite_eq_left ⟨hf,hc⟩, choices_eq hf.1]
  push_cast
  rfl

theorem gammaWeight_nonneg (k : Fin 4 → Order M) (f : Pts k → Pts k) :
    0 ≤ gammaWeight k f := by
  unfold gammaWeight
  split <;> positivity

end GraphClustering.Cycle.Diag
end
