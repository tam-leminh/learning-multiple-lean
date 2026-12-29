module

public import PathPatternCost
public import PathPatternCostPaths
public import PathPatternCostParams
public import PathPatternProduct

/-! Appendix N, Lean Lemma 18, Step 3. Apply the estimate to a connected
union of simple paths and extra edges. The joint bounded factor may use
all of the edge indicators at marked sites. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree

namespace GraphClustering.Path.Pattern

variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    {ℓ n m : ℕ} [NeZero ℓ] {δ R ρ C B τ : ℝ} {η : Param ℓ}
    {E : Finset (V × V)} {P M : Finset V} {s : Finset (V ↪ Fin n)}
    {L : J → ℕ} {p : ∀ j, Fin (L j + 1) ↪ V}
    {r : (Σ j, Fin (L j)) → E} {A : Finset E}
    {q : (V ↪ Fin n) → (V → Fin ℓ) → (V → Bool) → (Σ j, Fin (L j)) → ℝ}
    {G : (V ↪ Fin n) → (V → Fin ℓ) → (V → Bool) → (E → Bool) → ℝ}

/-- Equation (43) for one union of simple paths, with general deterministic
traversal weights and a degree factor depending jointly on the marked edges.
The second inequality is for a fixed image of one vertex. -/
theorem simple_paths_cost
    (hδ : 0 < δ) (hη : InBox δ R η) (hρ : 0 < ρ)
    (ht : |τ| ≤ 1 - ρ) (hcg : cg η * τ ^ 2 ≤ B) (hB : 0 < B) (hB' : B ≤ 1)
    (hC : uniformCost δ R B ρ ≤ C) (hn : 0 < n) (hn' : 2*C ≤ n)
    (h : CutConnected univ E) (hM : M = sites P p) (hm : P.card + 2 * Fintype.card J ≤ m)
    (hv : ∀ v, v ∈ P ∨ ∃ j i, p j i = v)
    (he : ∀ j, ∀ i : Fin (L j),
      (r ⟨j, i⟩).val = (p j i.castSucc, p j i.succ) ∨
      (r ⟨j, i⟩).val = (p j i.succ, p j i.castSucc))
    (hcov : ∀ e, (∃ j, r j = e) ∨ e ∈ A)
    (ha : ∀ e ∈ A, e.val.1 ∈ M ∨ e.val.2 ∈ M)
    (hq : ∀ f ∈ s, ∀ x z j, |q f x z j| ≤ interactionCap η B)
    (hloc : ∀ f ∈ s, ∀ x z (b b' : E → Bool),
      (∀ e, e.val.1 ∈ M ∨ e.val.2 ∈ M → b e = b' e) → G f x z b = G f x z b')
    (hG : ∀ f ∈ s, ∀ x z b, |G f x z b| ≤ C) :
    let W := ∑ f ∈ s, |average η.1
      (walkExpectation r A (mean η) τ (fun i => η.2 i / mean η) n (q f) (G f))|
    W ≤ costConstant C m ^ (rank E + 1) * (n / (n:ℝ)^rank E) * B ^ E.card ∧
    ∀ v : V, ∀ i : Fin n, (∀ f ∈ s, f v = i) →
      W ≤ costConstant C m ^ (rank E + 1) * (1 / (n:ℝ)^rank E) * B ^ E.card := by
  obtain ⟨hD, hh, ht1, ht2, hc, hc', hbase, par⟩ :=
    comparison_inputs hδ hη hρ ht hcg hB hB' hC
  have hd : ∀ v, v ∉ M → 2 ≤ degree E v := by
    rw [hM]
    refine degree_unmarked (p := p) ?_ hv
    intro j i
    have hi := (r ⟨j, i⟩).property
    rcases he j i with e | e
    · exact .inl (e ▸ hi)
    · exact .inr (e ▸ hi)
  have hm' : M.card ≤ m := by rw [hM]; exact (sites_card _ _).trans hm
  have hb (f) (hf : f ∈ s) := walk_edge_bound hD hh ht1 ht2 hc hc' hbase hn hn'
    (hq f hf) hcov ha (hloc f hf) (hG f hf)
  have hu := repeatedUnmarked_subset M r
  exact ⟨pattern_cost hn par h hd hm' hu (ht2.trans ht1) hb,
    pattern_cost_pinned hn par h hd hm' hu (ht2.trans ht1) hb⟩

end GraphClustering.Path.Pattern
end
