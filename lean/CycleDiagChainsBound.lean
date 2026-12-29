module

public import CycleDiagChainsLong
public import CycleDiagChainsCost
public import CycleDiagNetCost

/-! Appendix P, Step 2. Uniform estimate for each alternating component
of one factor type in a Wick diagram. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {α τ ι : Type*} [Fintype ι] [DecidableEq ι] {D L : ℝ}

/-- One factor between means is kept exactly. A short loop has no
dimension loss. For the remaining chains, K charges each slot, so the
pair of slots associated with one factor costs K². -/
theorem chain_bound {s : ℕ} {K : ℝ} (hK : D ≤ K^2) (loop : Bool) (T : Fin (s+1) → τ)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ)
    (hl : loop = true → 0 < s) (hn : 0 < Fintype.card ι) (hD : 1 ≤ D)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |contract loop (fun i => H (T i)) (X (T 0)) (X (T (Fin.last s)))| ≤
      chainCost loop (s+1) K L (Fintype.card ι) (X (T 0) ⬝ᵥ (H (T 0) *ᵥ X (T 0))) := by
  have hd (k : ℕ) : D^k ≤ K^(2*k) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (zero_le_one.trans hD) hK k
  cases loop with
  | false =>
    cases s with
    | zero =>
      rw [contract_single]
      simp [chainCost]
    | succ s =>
      have h := long_path (s := s) (fun i => H (T i)) (X (T 0)) (X (T (Fin.last (s+1))))
        hn hD (fun i => hH _) (fun i => h4 _) (hX _) (hX _)
      rw [chainCost, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega : s+1+1 ≠ 1)]
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hd _) (sq_nonneg _)) (by positivity))
  | true =>
    cases s with
    | zero => exact (lt_irrefl 0 (hl rfl)).elim
    | succ s =>
      cases s with
      | zero =>
        rw [contract_double]
        exact short_row_loop (hH _) (hH _) (h2 _) (h2 _)
      | succ s =>
        have h := long_loop (s := s) (fun i => H (T i)) (X (T 0))
          (X (T (Fin.last (s+2)))) hn hD (fun i => hH _) (fun i => h2 _) (fun i => h4 _)
        rw [chainCost, ite_eq_left rfl, ite_eq_right (by omega : s+1+1+1 ≠ 2)]
        exact h.trans (mul_le_mul_of_nonneg_right (hd _) (by positivity))

/-- The mate of the last entry lies on the same trace and therefore
provides the correct input vector for the last matrix. -/
theorem chain_component_bound {m f : α → α} (p : Pieces m f) (t : α → τ)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (c : p.C)
    (hm : ∀ a, t (m a) = t a) (hl : p.loop c = true → 0 < p.len c)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D) (_hL : 1 ≤ L)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |component p t H X c| ≤ chainCost (p.loop c) (p.len c+1) D L (Fintype.card ι)
      (X (t (p.slots ⟨c,0,false⟩)) ⬝ᵥ
        (H (t (p.slots ⟨c,0,false⟩)) *ᵥ X (t (p.slots ⟨c,0,false⟩)))) := by
  rw [component, ← p.mate, hm]
  have hd : D ≤ D^2 := by nlinarith
  exact chain_bound hd (p.loop c) (fun i => t (p.slots ⟨c,i,false⟩)) H X hl hn hD hH h2 h4 hX

end GraphClustering.Cycle.Diag
end
