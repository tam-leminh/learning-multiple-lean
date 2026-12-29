module

public import CycleDiagEncodeCodes

/-! Weighted decoding. Each code determines all orders. Given the
starting slots it determines the involution as well. The price of the
origins cancels exactly against the product of the trace factors. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Encoding

variable {τ : Type*} [Fintype τ] [DecidableEq τ] {M p r N : ℕ}

abbrev Diagram (τ : Type*) (M : ℕ) := Σ k : τ → Order M, Pts k → Pts k

def factor (k : τ → Order M) : ℝ :=
  ∏ i, 1 / (2 * ((k i).val : ℝ))

omit [DecidableEq τ] in
theorem factor_nonneg (k : τ → Order M) : 0 ≤ factor k :=
  prod_nonneg fun _ _ => by positivity

theorem factor_cancel (k : τ → Order M) :
    (Fintype.card (Origins k) : ℝ) * factor k = 1 := by
  unfold Origins factor
  rw [Fintype.card_pi, Nat.cast_prod, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm ((k i).val : ℝ)]
  have h : 0 < (k i).val := lt_of_lt_of_le (by decide : 0 < 3) (mem_Icc.mp (k i).property).1
  rw [one_div, mul_inv_cancel₀ (by positivity)]

structure Fits (step : Advance) (c : Code τ) (k : τ → Order M)
    (f : Pts k → Pts k) (start : Origins k) : Prop where
  total : ∀ i, (∑ j, c.2.2.1 ⟨i,j⟩) = 2*(k i).val
  cover : ∀ a : Pts k, ∃ b t, t < c.2.2.1 b ∧ blockPos step start c.2.2.1 b t = a
  act : ∀ b t, t < c.2.2.1 b → f (blockPos step start c.2.2.1 b t) =
    blockPos step start c.2.2.1 (c.2.1 b) (if c.2.2.2 b then c.2.2.1 b - 1 - t else t)

def Realizes (step : Advance) (c : Code τ) (x : Diagram τ M) : Prop :=
  ∃ start, Fits step c x.1 x.2 start

variable {step : Advance} {c : Code τ} {k : τ → Order M} {f g : Pts k → Pts k}

theorem block_realizes (b : BlockDiagram step k f) :
    Realizes step (⟨b.d,b.partner,b.len,b.rev⟩ : Code τ) (⟨k,f⟩ : Diagram τ M) :=
  ⟨b.start,b.total,b.cover,b.act⟩

omit [Fintype τ] [DecidableEq τ] in
theorem Realizes.orders {x y : Diagram τ M}
    (hx : Realizes step c x) (hy : Realizes step c y) : x.1 = y.1 := by
  obtain ⟨_,hx⟩ := hx
  obtain ⟨_,hy⟩ := hy
  funext i
  apply Subtype.ext
  have he := (hx.total i).symm.trans (hy.total i)
  omega

omit [Fintype τ] [DecidableEq τ] in
theorem Fits.unique {start : Origins k}
    (hf : Fits step c k f start) (hg : Fits step c k g start) : f = g := by
  funext a
  obtain ⟨b,t,ht,rfl⟩ := hf.cover a
  exact (hf.act b t ht).trans (hg.act b t ht).symm

/-- For a fixed code the total weight of all compatible diagrams is at
most one. This includes codes representing no diagram. -/
theorem realized_weight (s : Finset (Diagram τ M))
    (hs : ∀ x ∈ s, Realizes step c x) : (∑ x ∈ s, factor x.1) ≤ 1 := by
  rcases s.eq_empty_or_nonempty with he|⟨⟨k₀,f₀⟩,h₀⟩
  · simp [he]
  have he (x) (hx : x ∈ s) : x.1 = k₀ := (hs x hx).orders (hs _ h₀)
  have hstart (x : s) :
      ∃ start : Origins k₀, ∃ g : Pts k₀ → Pts k₀,
        x.val = ⟨k₀,g⟩ ∧ Fits step c k₀ g start := by
    obtain ⟨⟨k',g⟩,hx⟩ := x
    have hk : k' = k₀ := he _ hx
    subst k'
    obtain ⟨start, hf⟩ := hs _ hx
    exact ⟨start,g,rfl,hf⟩
  choose start hstart using hstart
  have hinj : Function.Injective start := by
    intro x y hxy
    obtain ⟨g,hg,hx⟩ := hstart x
    obtain ⟨g',hg',hy⟩ := hstart y
    rw [hxy] at hx
    apply Subtype.ext
    rw [hg, hg', hx.unique hy]
  have hc : s.card ≤ Fintype.card (Origins k₀) := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective start hinj
  rw [sum_congr rfl (fun x hx => congrArg factor (he x hx)), sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (factor_nonneg k₀)).trans_eq
    (factor_cancel k₀)

end GraphClustering.Cycle.Diag.Encoding
end
