module

public import CycleDiagEncodeWeight

/-! Combine the coding, order budget and exact normalization. This
argument applies equally to a restricted subfamily of the diagrams. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Encoding

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r N : ℕ}

open scoped Classical

theorem covered_weight {step : Advance} (s : Finset (Diagram τ M))
    (t : Finset (Code τ)) (hs : ∀ x ∈ s, ∃ c ∈ t, Realizes step c x) :
    (∑ x ∈ s, factor x.1) ≤ (t.card : ℝ) := by
  calc
    _ ≤ ∑ x ∈ s, ∑ c ∈ t, if Realizes step c x then factor x.1 else 0 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨c,hc,h⟩ := hs x hx
      refine le_trans ?_ (single_le_sum (f := fun c =>
        if Realizes step c x then factor x.1 else 0) ?_ hc)
      · rw [ite_eq_left h]
      · intro d _
        split
        · exact factor_nonneg _
        · exact le_rfl
    _ = ∑ c ∈ t, ∑ x ∈ s with Realizes step c x, factor x.1 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => (sum_filter _ _).symm
    _ ≤ ∑ _c ∈ t, (1:ℝ) := sum_le_sum fun _ _ =>
      realized_weight _ (fun _ hx => (mem_filter.mp hx).2)
    _ = _ := by simp

end GraphClustering.Cycle.Diag.Encoding

namespace GraphClustering.Cycle.Diag
open Encoding
open scoped Classical

def encodeConstant : ℝ := 2^12 * 4

theorem encodeConstant_ge_one : 1 ≤ encodeConstant := by norm_num [encodeConstant]

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r : ℕ}

/-- A subfamily of diagrams classified by p string pairs and r mean
blocks. The block decomposition is used only as an existence witness. -/
theorem weighted_code_count {step : Advance} (s : Finset (Diagram τ M))
    (h : ∀ x ∈ s, Nonempty (BlockDiagram step x.1 x.2) ∧
      P x.1 x.2 = p ∧ R x.1 x.2 = r ∧ R x.1 x.2 ≤ 2*P x.1 x.2) :
    (∑ x ∈ s, factor x.1) ≤
      encodeConstant^p * (p:ℝ)^p * ((2*Fintype.card τ*M).choose (p+r) : ℝ) := by
  rcases s.eq_empty_or_nonempty with h₀|⟨y,hy⟩
  · rw [h₀, sum_empty, encodeConstant]
    positivity
  obtain ⟨_,hp,hr,hrp⟩ := h y hy
  rw [hp,hr] at hrp
  let N := 2 * Fintype.card τ * M
  have hs (x) (hx : x ∈ s) : ∃ c ∈ codes τ p r N, Realizes step c x := by
    obtain ⟨⟨b⟩,hp',hr',_⟩ := h x hx
    exact ⟨_,block_code_mem b hp' hr',block_realizes b⟩
  refine (covered_weight s _ hs).trans ?_
  unfold encodeConstant
  exact_mod_cast codes_card_le τ N hrp

theorem residual_count_of_blocks (M : ℕ) (mix : Bool) (p r : ℕ)
    (step : Advance)
    (h : ∀ (k : τ → Order M) (f : Pts k → Pts k), Valid k mix f → Residual k f →
      Nonempty (BlockDiagram step k f) ∧ R k f ≤ 2 * P k f) :
    (∑ k : τ → Order M, ∑ f : Pts k → Pts k,
      if Valid k mix f ∧ Residual k f ∧ P k f = p ∧ R k f = r then
        ∏ i, 1 / (2 * ((k i).val : ℝ)) else 0) ≤
      encodeConstant^p * (p:ℝ)^p * ((2*Fintype.card τ*M).choose (p+r) : ℝ) := by
  let keep (x : Diagram τ M) : Prop :=
    Valid x.1 mix x.2 ∧ Residual x.1 x.2 ∧ P x.1 x.2 = p ∧ R x.1 x.2 = r
  refine le_trans (Fintype.sum_sigma
      (fun x : Diagram τ M => if keep x then factor x.1 else 0)).symm.le ?_
  rw [← sum_filter]
  apply weighted_code_count (step := step)
  intro x hx
  obtain ⟨hvalid,hres,hp,hr⟩ := (mem_filter.mp hx).2
  obtain ⟨hb,hle⟩ := h x.1 x.2 hvalid hres
  exact ⟨hb,hp,hr,hle⟩

end GraphClustering.Cycle.Diag
end
