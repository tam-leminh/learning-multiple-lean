module
public import CycleDiagChainsBound
public import CycleDiagNetFactor
public import CycleDiagComponentsClass

/-! Appendix P. The sum over one index type, before any regrouping into
strings. We retain all internal mean factors and distinguish short loops,
long loops and paths with at least two factors. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {α τ ι : Type*} [Fintype ι] [DecidableEq ι] {D L : ℝ}

theorem contract_identity {s : ℕ} (loop : Bool) (u v : ι → ℝ) :
    contract loop (fun _ : Fin s => 1) u v =
    if loop then (Fintype.card ι : ℝ) else u ⬝ᵥ v := by
  cases loop <;> simp [contract_path, contract_loop]

variable [Fintype α] [DecidableEq α] {m f : α → α}

/-- The column contraction for arbitrary directions, including zero. -/
theorem netSum_columns (t : α → τ) (R : Finset α) (X : τ → ι → ℝ) (p : Pieces m f)
    (hm : Function.Involutive m) (hf : Function.Involutive f)
    (ht : ∀ a, t (m a) = t a) (hR : ∀ a, a ∈ R ↔ m a ∉ R) :
    netSum t m f R (fun _ => 1) X =
      ∏ c, if p.loop c then (Fintype.card ι : ℝ)
      else X (t (p.slots ⟨c,0,false⟩)) ⬝ᵥ X (t (p.slots ⟨c,Fin.last (p.len c),true⟩)) := by
  rw [netSum_eq _ _ _ _ p hm hf ht hR (fun _ => Matrix.isSymm_one)]
  simp only [component, contract_identity]

/-- For unit or shorter directions only the column loops cost dimension. -/
theorem netSum_columns_bound (t : α → τ) (R : Finset α) (X : τ → ι → ℝ) (p : Pieces m f)
    (hm : Function.Involutive m) (hf : Function.Involutive f)
    (ht : ∀ a, t (m a) = t a) (hR : ∀ a, a ∈ R ↔ m a ∉ R)
    (hX : ∀ i, Real.sqrt (X i ⬝ᵥ X i) ≤ 1) :
    |netSum t m f R (fun _ => 1) X| ≤
      (Fintype.card ι : ℝ) ^ (univ.filter fun c => p.loop c = true).card := by
  rw [netSum_columns t R X p hm hf ht hR, abs_prod, ← prod_const, prod_filter]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
  cases h : p.loop c
  · exact column_path_bound (hX _) (hX _)
  · exact (abs_of_nonneg (Nat.cast_nonneg _)).le

/-- Exact per-factor accounting of the four cases. The two slots of
a long factor jointly cost D. -/
def componentCost (loop : Bool) (s : ℕ) (D L n z : ℝ) : ℝ :=
  if loop then
    if s = 2 then n else D^s * n^((s:ℝ)/3)
  else
    if s = 1 then |z| else D^s * L^2 * n^(((s:ℝ)-2)/3)

theorem componentCost_eq (loop : Bool) (s : ℕ) (hD : 0 ≤ D) (L n z : ℝ) :
    componentCost loop s D L n z = chainCost loop s (Real.sqrt D) L n z := by
  simp only [chainCost, componentCost, pow_mul, Real.sq_sqrt hD]

/-- One bound for the full row sum. The lengths and the first quadratics
are read off from the original labelled components. -/
theorem netSum_chain_bound (t : α → τ) (R : Finset α)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (p : Pieces m f)
    (hm : Function.Involutive m) (hf : Function.Involutive f)
    (ht : ∀ a, t (m a) = t a) (hc : ∀ a, f a ≠ a → t (f a) ≠ t a)
    (hR : ∀ a, a ∈ R ↔ m a ∉ R)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |netSum t m f R H X| ≤
      ∏ c, componentCost (p.loop c) (p.len c+1) D L (Fintype.card ι)
        (X (t (p.slots ⟨c,0,false⟩)) ⬝ᵥ
          (H (t (p.slots ⟨c,0,false⟩)) *ᵥ X (t (p.slots ⟨c,0,false⟩)))) := by
  rw [netSum_eq t R H X p hm hf ht hR hH, abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun c _ => ?_
  have hd := zero_le_one.trans hD
  rw [componentCost_eq _ _ hd, component, ← p.mate, ht]
  exact chain_bound (Real.sq_sqrt hd).symm.le (p.loop c)
    (fun i => t (p.slots ⟨c,i,false⟩)) H X (p.loop_pos t ht hc c) hn hD hH h2 h4 hX

end GraphClustering.Cycle.Diag
end
