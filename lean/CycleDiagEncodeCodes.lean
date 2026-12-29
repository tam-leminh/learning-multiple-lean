module

public import CycleDiagEncodeLengths

/-! The code for the cut traces consists of the ordered counts of blocks
on each trace, a pairing, one length per matched pair or mean block, and
a direction at each use. Origins are omitted for the weighted count. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Encoding

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r N : ℕ}

abbrev Settings (α : Type*) := Σ _ : α → α, (α → ℕ) × (α → Bool)

abbrev Code (τ : Type*) := Σ d : τ → ℕ, Settings (Blocks d)

open scoped Classical in
def settings (α : Type*) [Fintype α] [DecidableEq α] (p r N : ℕ) :
    Finset (Settings α) :=
  (univ.filter fun h : α → α => Pairing h p r).sigma fun h =>
    (lengths h N) ×ˢ (univ : Finset (α → Bool))

def codes (τ : Type*) [Fintype τ] [DecidableEq τ] (p r N : ℕ) :
    Finset (Code τ) :=
  (vectors τ (2*p+r)).sigma fun d => settings (Blocks d) p r N

theorem mem_codes {d : τ → ℕ} {h : Blocks d → Blocks d}
    {l : Blocks d → ℕ} {v : Blocks d → Bool} :
    (⟨d,h,l,v⟩ : Code τ) ∈ codes τ p r N ↔
      d ∈ vectors τ (2*p+r) ∧ Pairing h p r ∧ l ∈ lengths h N := by
  simp only [codes, mem_sigma, settings, mem_filter, mem_univ, true_and,
    mem_product, and_true]

private theorem settings_card (α : Type*) [Fintype α] [DecidableEq α] (p r N : ℕ) :
    (settings α p r N).card ≤
      (2 ^ Fintype.card α * Fintype.card α ^ p) *
      (N.choose (p+r) * 2 ^ Fintype.card α) := by
  classical
  let s := univ.filter (fun h : α → α => Pairing h p r)
  have hs (h) (hh : h ∈ s) : Pairing h p r := (mem_filter.mp hh).2
  unfold settings
  rw [card_sigma]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (pairing_card s hs))
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro h hh
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_bool]
  exact Nat.mul_le_mul_right _ ((hs h hh).lengths_card _)

theorem codes_card (τ : Type*) [Fintype τ] [DecidableEq τ] (p r N : ℕ) :
    (codes τ p r N).card ≤
      2 ^ (2*p+r) * ((2 ^ (2*p+r) * (2*p+r) ^ p) *
      (N.choose (p+r) * 2 ^ (2*p+r))) := by
  unfold codes
  rw [card_sigma]
  refine le_trans ?_ (Nat.mul_le_mul_right _ (vectors_le_two τ _))
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro d hd
  have hb : Fintype.card (Blocks d) ≤ 2*p+r := by
    simp only [Blocks, Fintype.card_sigma, Fintype.card_fin]
    exact (mem_vectors.mp hd).2
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hb
  exact (settings_card _ _ _ _).trans (Nat.mul_le_mul
    (Nat.mul_le_mul he (Nat.pow_le_pow_left hb _)) (Nat.mul_le_mul_left _ he))

/-- Three binary tables and at most 4p possibilities per stored partner
index. The constant is independent of all orders and the trace count. -/
theorem codes_card_le (τ : Type*) [Fintype τ] [DecidableEq τ] (N : ℕ)
    (hr : r ≤ 2*p) :
    (codes τ p r N).card ≤ (2^12 * 4)^p * p^p * N.choose (p+r) := by
  have hd : 2*p+r ≤ 4*p := by omega
  have ht := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  refine (codes_card τ p r N).trans ?_
  refine (Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul ht
    (Nat.pow_le_pow_left hd p)) (Nat.mul_le_mul_left _ ht))).trans_eq ?_
  rw [mul_pow (2^12), mul_pow 4,
      show (2^12 : ℕ)^p = (2^(4*p))^3 by rw [← pow_mul, ← pow_mul, show 12*p = 4*p*3 by ring]]
  ring

variable {step : Advance} {k : τ → Order M} {f : Pts k → Pts k}

omit [DecidableEq τ] in
theorem trace_budget (k : τ → Order M) :
    (∑ i, 2 * (k i).val) ≤ 2 * Fintype.card τ * M := by
  have h : ∀ i ∈ (univ : Finset τ), 2*(k i).val ≤ 2*M :=
    fun i _ => Nat.mul_le_mul_left 2 (mem_Icc.mp (k i).property).2
  refine (sum_le_card_nsmul _ _ _ h).trans_eq ?_
  rw [card_univ, smul_eq_mul]
  ring

theorem block_code_mem (b : BlockDiagram step k f) (hp : P k f = p) (hr : R k f = r) :
    (⟨b.d,b.partner,b.len,b.rev⟩ : Code τ) ∈
      codes τ p r (2 * Fintype.card τ * M) := by
  have hpair : Pairing b.partner p r :=
    ⟨b.inv, b.fixed.trans hr, b.moved.trans (congrArg (2 * ·) hp)⟩
  refine mem_codes.mpr ⟨mem_vectors.mpr ⟨?_,?_⟩, hpair,
    mem_lengths.mpr ⟨⟨b.pos,?_⟩,b.same⟩⟩
  · intro i
    have he := b.total i
    have ht : 0 < 2*(k i).val := Nat.mul_pos (by decide)
      (lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp (k i).property).1)
    by_contra! hz
    have : IsEmpty (Fin (b.d i)) := ⟨fun j => (Nat.not_lt_of_ge
      (show b.d i ≤ j.val by omega)) j.isLt⟩
    rw [sum_of_isEmpty] at he
    exact ht.ne he
  · have h := hpair.card
    simp only [Blocks, Fintype.card_sigma, Fintype.card_fin] at h
    exact h.le
  · rw [Fintype.sum_sigma]
    exact (sum_congr rfl (fun i _ => b.total i)).le.trans (trace_budget k)

end GraphClustering.Cycle.Diag.Encoding
end
