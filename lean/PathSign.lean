module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Appendix N, Lean Lemma 18, Steps 3 and 5. Use one ordered pair per undirected edge.
Fair vertex signs induce independent fair edge signs on a spanning tree.
The remaining edges each cost at most two. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path

open Finset

variable {V : Type*}

/-- Every edge lies in the support, and an edge crosses every nontrivial cut.
The ambient vertex type may include unused vertices. -/
structure CutConnected (S : Finset V) (E : Finset (V × V)) : Prop where
  nonempty : S.Nonempty
  ends : ∀ e ∈ E, e.1 ∈ S ∧ e.2 ∈ S
  cross : ∀ s : Finset V, s ⊂ S → s.Nonempty →
    ∃ e ∈ E, (e.1 ∈ s ∧ e.2 ∉ s) ∨ (e.2 ∈ s ∧ e.1 ∉ s)

/-- Convert the Boolean community label to its real sign. -/
def vertexSign (b : Bool) : ℝ := if b then 1 else -1

private def changeSign [DecidableEq V] (x : V) (z : V → Bool) : V → Bool :=
  fun u => if u = x then !(z u) else z u

private lemma changeSign_involutive [DecidableEq V] (x : V) :
    Function.Involutive (changeSign x) := by
  intro z
  funext u
  by_cases hu : u = x <;> simp [changeSign, hu]

private def edgeTest (f : V × V → ℝ → ℝ) (z : V → Bool) (e : V × V) : ℝ :=
  f e (vertexSign (z e.1) * vertexSign (z e.2))

private def edgeMean (f : V × V → ℝ → ℝ) (e : V × V) : ℝ := (f e 1 + f e (-1))/2

variable [Fintype V] [DecidableEq V]

private def Factorizes (T : Finset (V × V)) : Prop :=
  ∀ f : V × V → ℝ → ℝ, (∑ z : V → Bool, ∏ e ∈ T, edgeTest f z e) =
    (2:ℝ)^(Fintype.card V) * ∏ e ∈ T, edgeMean f e

private lemma factorizes_empty : Factorizes (∅ : Finset (V × V)) := by
  classical
  intro f
  simp

omit [Fintype V] in
private lemma leaf_pair (x : V) (e : V × V)
    (hx : (e.1 = x ∧ e.2 ≠ x) ∨ (e.2 = x ∧ e.1 ≠ x))
    (f : V × V → ℝ → ℝ) (z : V → Bool) :
    edgeTest f z e + edgeTest f (changeSign x z) e = 2 * edgeMean f e := by
  have h₁ : changeSign x z e.1 = !(z e.1) ∧ changeSign x z e.2 = z e.2 ∨
      changeSign x z e.2 = !(z e.2) ∧ changeSign x z e.1 = z e.1 := by
    rcases hx with h | h
    · left; simp [changeSign, h.1, h.2]
    · right; simp [changeSign, h.1, h.2]
  unfold edgeTest edgeMean
  rcases h₁ with h₁ | h₁ <;> rw [h₁.1, h₁.2] <;>
    cases z e.1 <;> cases z e.2 <;> simp [vertexSign] <;> ring

/-- Reversing the new vertex label fixes every old edge sign and reverses
the new one. Pairing label vectors gives the fair-sign average. -/
private lemma factorizes_insert {s : Finset V} {T : Finset (V × V)}
    (hT : Factorizes T) (hends : ∀ e ∈ T, e.1 ∈ s ∧ e.2 ∈ s)
    {x : V} (hx : x ∉ s) (e : V × V)
    (he : (e.1 = x ∧ e.2 ∈ s) ∨ (e.2 = x ∧ e.1 ∈ s)) : Factorizes (insert e T) := by
  intro f
  have hnew : e ∉ T := by
    intro hem
    obtain ⟨ha,hb⟩ := hends e hem
    rcases he with h | h
    · exact hx (h.1 ▸ ha)
    · exact hx (h.1 ▸ hb)
  have hcross : (e.1 = x ∧ e.2 ≠ x) ∨ (e.2 = x ∧ e.1 ≠ x) :=
    he.imp (fun h => ⟨h.1, ne_of_mem_of_not_mem h.2 hx⟩)
      (fun h => ⟨h.1, ne_of_mem_of_not_mem h.2 hx⟩)
  let p (z : V → Bool) := ∏ a ∈ insert e T, edgeTest f z a
  have hpair (z : V → Bool) :
      p z + p (changeSign x z) = 2 * edgeMean f e * ∏ a ∈ T, edgeTest f z a := by
    have hf : (∏ a ∈ T, edgeTest f (changeSign x z) a) = ∏ a ∈ T, edgeTest f z a := by
      refine prod_congr rfl fun a ha => ?_
      obtain ⟨hu,hv⟩ := hends a ha
      simp only [edgeTest, changeSign, ite_eq_right (ne_of_mem_of_not_mem hu hx),
        ite_eq_right (ne_of_mem_of_not_mem hv hx)]
    dsimp only [p]
    rw [prod_insert hnew, prod_insert hnew, hf, ← add_mul, leaf_pair x e hcross]
  have hs := sum_congr (s₁ := univ) rfl (fun z _ => hpair z)
  have hperm := Fintype.sum_bijective _ (changeSign_involutive x).bijective
    (fun z => p (changeSign x z)) p (fun _ => rfl)
  rw [sum_add_distrib, hperm, ← mul_sum, hT f] at hs
  rw [prod_insert hnew]
  change (∑ z, p z) = _
  linarith only [hs]

private def Covers (E : Finset (V × V)) (s : Finset V) : Prop :=
  ∃ T ⊆ E, T.card + 1 = s.card ∧ (∀ e ∈ T, e.1 ∈ s ∧ e.2 ∈ s) ∧ Factorizes T

/-- Extend a maximal covered set across a cut until it spans S. -/
private lemma sign_spanning {S : Finset V} {E : Finset (V × V)} (h : CutConnected S E) :
    ∃ T ⊆ E, T.card + 1 = S.card ∧ Factorizes T := by
  classical
  let A := S.powerset.filter (Covers E)
  have hA : A.Nonempty := by
    obtain ⟨x,hx⟩ := h.nonempty
    refine ⟨{x}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx), ?_⟩⟩
    exact ⟨∅, empty_subset _, by simp, by simp, factorizes_empty⟩
  obtain ⟨s,hs,hmax⟩ := exists_max_image A Finset.card hA
  obtain ⟨hs', T, hT, hc, hends, hf⟩ := mem_filter.mp hs
  have hsS := mem_powerset.mp hs'
  by_cases heq : s = S
  · exact ⟨T,hT,hc.trans (congrArg Finset.card heq),hf⟩
  have hne : s.Nonempty := card_pos.mp (by omega)
  obtain ⟨e,he,hcut⟩ := h.cross s (Finset.ssubset_iff_subset_ne.mpr ⟨hsS, heq⟩) hne
  have hnew : e ∉ T := by
    intro hem
    exact hcut.elim (fun a => a.2 (hends e hem).2) (fun b => b.2 (hends e hem).1)
  obtain ⟨x,hx,hout,hother⟩ : ∃ x ∈ S, x ∉ s ∧
      ((e.1 = x ∧ e.2 ∈ s) ∨ (e.2 = x ∧ e.1 ∈ s)) := by
    rcases hcut with hc | hc
    · exact ⟨e.2, (h.ends e he).2, hc.2, Or.inr ⟨rfl,hc.1⟩⟩
    · exact ⟨e.1, (h.ends e he).1, hc.2, Or.inl ⟨rfl,hc.1⟩⟩
  have hnext : insert x s ∈ A := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hx hsS), insert e T, insert_subset he hT,
      ?_, ?_, factorizes_insert hf hends hout e hother⟩
    · rw [card_insert_of_notMem hnew, card_insert_of_notMem hout, hc]
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · simp only [mem_insert]
        exact hother.elim (fun w => ⟨Or.inl w.1, Or.inr w.2⟩)
          (fun w => ⟨Or.inr w.2, Or.inl w.1⟩)
      · exact ⟨mem_insert_of_mem (hends a ha).1, mem_insert_of_mem (hends a ha).2⟩
  have hle := hmax _ hnext
  rw [card_insert_of_notMem hout] at hle
  omega

/-- On a tree the fair edge signs are independent. Testing with arbitrary
real functions of individual signs gives their full product law. -/
theorem tree_sign_product {S : Finset V} {E : Finset (V × V)} (h : CutConnected S E)
    (htree : E.card + 1 = S.card) (f : V × V → ℝ → ℝ) :
    (∑ z : V → Bool, ∏ e ∈ E, f e (vertexSign (z e.1) * vertexSign (z e.2))) /
        (2:ℝ)^Fintype.card V = ∏ e ∈ E, (f e 1 + f e (-1))/2 := by
  obtain ⟨T,hT,hc,hf⟩ := sign_spanning h
  have hte := eq_of_subset_of_card_le hT (by omega)
  subst T
  rw [div_eq_iff (by positivity)]
  exact (hf f).trans (mul_comm _ _)

omit [Fintype V] [DecidableEq V] in
private lemma factor_range {τ : ℝ} (hτ : |τ| ≤ 1) (a b : Bool) :
    0 ≤ 1 + τ * (vertexSign a * vertexSign b) ∧ 1 + τ * (vertexSign a * vertexSign b) ≤ 2 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hτ
  cases a <;> cases b <;> simp [vertexSign] <;> constructor <;> linarith

/-- Lemma 18, Step 3. U consists of the edges retaining a sign factor. A
spanning tree contributes one on average, and each edge off it costs at
most two. The exponent is the cycle rank of the original connected graph,
including when the support consists of one vertex. -/
theorem sign_average_le {S : Finset V} {E U : Finset (V × V)}
    (h : CutConnected S E) (hU : U ⊆ E) {τ : ℝ} (hτ : |τ| ≤ 1) :
    (∑ z : V → Bool, ∏ e ∈ U, (1 + τ * (vertexSign (z e.1) * vertexSign (z e.2)))) /
      (2:ℝ)^Fintype.card V ≤ 2^(E.card + 1 - S.card) := by
  obtain ⟨T,hT,hc,hf⟩ := sign_spanning h
  let f (e : V × V) (s : ℝ) := if e ∈ U then 1 + τ*s else 1
  have hm : ∀ e, edgeMean f e = 1 := by
    intro e
    unfold edgeMean f
    split <;> ring
  have htree : (∑ z : V → Bool, ∏ e ∈ T, edgeTest f z e) = (2:ℝ)^Fintype.card V := by
    simpa only [hm, prod_const_one, mul_one] using hf f
  have hr (z : V → Bool) (e : V × V) : 0 ≤ edgeTest f z e ∧ edgeTest f z e ≤ 2 := by
    unfold edgeTest f
    split
    · exact factor_range hτ _ _
    · norm_num
  have hpoint (z : V → Bool) :
      (∏ e ∈ U, (1 + τ * (vertexSign (z e.1) * vertexSign (z e.2)))) ≤
        2^(E.card + 1 - S.card) * ∏ e ∈ T, edgeTest f z e := by
    calc
      _ = ∏ e ∈ U, edgeTest f z e :=
        prod_congr rfl (fun e he => by simp only [edgeTest, f, he, ite_true])
      _ = ∏ e ∈ E, edgeTest f z e := prod_subset hU fun e _ he => by simp [edgeTest, f, he]
      _ = (∏ e ∈ E \ T, edgeTest f z e) * ∏ e ∈ T, edgeTest f z e :=
        (prod_sdiff hT).symm
      _ ≤ (∏ _e ∈ E \ T, (2:ℝ)) * ∏ e ∈ T, edgeTest f z e :=
        mul_le_mul_of_nonneg_right
          (prod_le_prod₀ (fun e _ => (hr z e).1) (fun e _ => (hr z e).2))
          (prod_nonneg fun e _ => (hr z e).1)
      _ = _ := by rw [prod_const, card_sdiff_of_subset hT, ← hc, Nat.add_sub_add_right]
  rw [div_le_iff₀ (by positivity)]
  apply le_trans (sum_le_sum (s := univ) fun z _ => hpoint z)
  rw [← mul_sum, htree]

end GraphClustering.Path
end
