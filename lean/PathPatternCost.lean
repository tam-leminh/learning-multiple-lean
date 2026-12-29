module

public import PathPatternCostAverage

/-! Appendix N, Lean Lemma 18, Step 3. Sum over placements with or without
a prescribed root, keeping the power of B for every edge. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {E U : Finset (V × V)} {M : Finset V}
    {w a : I → ℝ} {C B τ : ℝ} {m n : ℕ}

/-- Here m bounds the number of marks, irrespective of the path lengths. -/
def costConstant (C : ℝ) (m : ℕ) : ℝ :=
  C ^ (16 * (m + 1)) * Real.exp C

theorem costConstant_ge_one (hC : 1 ≤ C) (m : ℕ) : 1 ≤ costConstant C m :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
    (Real.one_le_exp (le_trans zero_le_one hC))

omit [DecidableEq V] in
private theorem correction_le (hn : 0 < n) (hC : 0 ≤ C) (hv : Fintype.card V ≤ n) :
    (1 + C / n)^E.card ≤ Real.exp C ^ (rank E + 1) := by
  have he : E.card ≤ (rank E + 1) * n := by
    rw [Nat.add_mul, one_mul]
    have := Nat.le_mul_of_pos_right (rank E) hn
    unfold rank at *
    omega
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hx : 1 + C / n ≤ Real.exp (C / n) := by
    rw [add_comm]
    exact Real.add_one_le_exp _
  apply le_trans (pow_le_pow_left₀ (by positivity) hx E.card)
  rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
  apply Real.exp_le_exp.mpr
  rw [← mul_div_assoc, div_le_iff₀ hn', mul_right_comm _ C]
  apply mul_le_mul_of_nonneg_right _ hC
  exact_mod_cast he

/-- Conditional edge estimates imply the required bound per embedding.
The correction for repeated edges only costs a constant to the rank plus one. -/
theorem embedding_bound (hn : 0 < n) (hv : Fintype.card V ≤ n)
    (p : Parameters w a C B) (h : CutConnected univ E)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (hm' : M.card ≤ m)
    (hu : U ⊆ E) (ht : |τ| ≤ 1)
    {F : (V → I) → (V → Bool) → ℝ} (hb : EdgeBound E M U a C τ n F) :
    |average w F| ≤ costConstant C m ^ (rank E + 1) * B ^ E.card / (n:ℝ)^E.card := by
  have hC : 1 ≤ C := le_trans (by norm_num) p.large
  have hC' : 0 ≤ C := le_trans zero_le_one hC
  have hB := p.b_nonneg
  have he : 9 * (rank E + M.card) + 1 + (touched E M).card + rank E ≤
      16 * (m+1) * (rank E + 1) := by
    have hh := touched_card hm
    rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul, Nat.mul_add m, Nat.mul_one, Nat.mul_add 16, Nat.mul_add 16]
    omega
  have hc : C ^ (9 * (rank E + M.card)) * C * C^(touched E M).card * 2^rank E ≤
      (C ^ (16 * (m+1))) ^ (rank E + 1) := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) p.large (rank E)) (by positivity)) ?_
    rw [← pow_succ, ← pow_add, ← pow_add, ← pow_mul]
    exact pow_le_pow_right₀ hC he
  refine (average_le p h hm hu ht hb).trans ?_
  rw [costConstant, mul_pow]
  have hi := mul_le_mul hc (correction_le (E := E) hn hC' hv)
    (by positivity) (by positivity)
  apply le_trans _ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hi (pow_nonneg hB E.card)) (by positivity))
  exact le_of_eq (by ring)


variable {s : Finset (V ↪ Fin n)}
  {F : (V ↪ Fin n) → (V → I) → (V → Bool) → ℝ}

private theorem sum_bound (hn : 0 < n)
    (p : Parameters w a C B) (h : CutConnected univ E)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (hm' : M.card ≤ m)
    (hu : U ⊆ E) (ht : |τ| ≤ 1)
    (hb : ∀ f ∈ s, EdgeBound E M U a C τ n (F f))
    {d k : ℕ} (hs : s.card ≤ n ^ d) (hd : rank E + d = E.card + k) :
    (∑ f ∈ s, |average w (F f)|) ≤
      costConstant C m ^ (rank E + 1) * ((n:ℝ)^k / (n:ℝ)^rank E) * B ^ E.card := by
  have hB := p.b_nonneg
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 ≤ costConstant C m :=
    le_trans zero_le_one (costConstant_ge_one (le_trans (by norm_num) p.large) _)
  have hh (f : V ↪ Fin n) (hf : f ∈ s) :
      |average w (F f)| ≤ costConstant C m ^ (rank E + 1) * B ^ E.card / (n:ℝ)^E.card := by
    have hv : Fintype.card V ≤ n := by simpa using Fintype.card_le_of_injective f f.injective
    exact embedding_bound hn hv p h hm hm' hu ht (hb f hf)
  refine (sum_le_sum hh).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine le_trans (mul_le_mul_of_nonneg_right
    (show (s.card : ℝ) ≤ (n:ℝ)^d by exact_mod_cast hs) (by positivity)) ?_
  have he : (n:ℝ)^d / (n:ℝ)^E.card = (n:ℝ)^k / (n:ℝ)^rank E := by
    rw [div_eq_div_iff (by positivity) (by positivity), mul_comm, ← pow_add, ← pow_add,
      hd, Nat.add_comm E.card k]
  rw [← he]
  exact le_of_eq (by ring)

/-- Equation (43). An arbitrary subset of injective placements is allowed. -/
theorem pattern_cost (hn : 0 < n)
    (p : Parameters w a C B) (h : CutConnected univ E)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (hm' : M.card ≤ m)
    (hu : U ⊆ E) (ht : |τ| ≤ 1)
    (hb : ∀ f ∈ s, EdgeBound E M U a C τ n (F f)) :
    (∑ f ∈ s, |average w (F f)|) ≤
      costConstant C m ^ (rank E + 1) * (n / (n:ℝ)^rank E) * B ^ E.card := by
  have hs : s.card ≤ n ^ Fintype.card V := by
    let code (f : s) := fun v => f.val v
    have hinj : Function.Injective code := by
      intro f g he
      apply Subtype.ext
      apply Function.Embedding.ext
      intro v
      exact congrFun he v
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
      Fintype.card_le_of_injective code hinj
  simpa only [pow_one] using sum_bound hn p h hm hm' hu ht hb hs (rank_eq h)

/-- Prescribing the image of one vertex saves a factor n. This includes
the single-vertex pattern, where all path factors have length zero. -/
theorem pattern_cost_pinned (hn : 0 < n)
    (p : Parameters w a C B) (h : CutConnected univ E)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (hm' : M.card ≤ m)
    (hu : U ⊆ E) (ht : |τ| ≤ 1)
    (hb : ∀ f ∈ s, EdgeBound E M U a C τ n (F f))
    (r : V) (i : Fin n) (hp : ∀ f ∈ s, f r = i) :
    (∑ f ∈ s, |average w (F f)|) ≤
      costConstant C m ^ (rank E + 1) * (1 / (n:ℝ)^rank E) * B ^ E.card := by
  have hs : s.card ≤ n ^ (Fintype.card V - 1) := by
    let T := {v : V // v ≠ r}
    let code (f : s) := fun v : T => f.val v.val
    have hinj : Function.Injective code := by
      intro f g he
      apply Subtype.ext
      apply Function.Embedding.ext
      intro v
      by_cases hv : v = r
      · exact hv ▸ (hp f f.property).trans (hp g g.property).symm
      · exact congrFun he ⟨v, hv⟩
    have hc : Fintype.card T = Fintype.card V - 1 := by
      change Fintype.card {v : V // ¬v = r} = _
      rw [Fintype.card_subtype_compl (fun v => v = r)]
      simp
    simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, hc] using
      Fintype.card_le_of_injective code hinj
  have hd : rank E + (Fintype.card V - 1) = E.card + 0 := by
    have := rank_eq h
    have := Fintype.card_pos_iff.mpr ⟨r⟩
    omega
  simpa only [pow_zero] using sum_bound hn p h hm hm' hu ht hb hs hd

end GraphClustering.Path.Pattern
end
