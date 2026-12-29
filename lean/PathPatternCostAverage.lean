module

public import PathPatternCostGraph

/-! Independent propensity and sign averages for an arbitrary pattern.
The propensity is scaled by the common interaction bound times √D, so the
second moment at a degree-two site is at most B. -/

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {E U : Finset (V × V)} {M : Finset V}
    {w a : I → ℝ} {C B τ : ℝ}

/-- A common constant bounds the scaled propensity and the cost of replacing
one missing degree-two moment. -/
structure Parameters (w a : I → ℝ) (C B : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  pos : ∀ i, 0 ≤ a i
  bound : ∀ i, a i ≤ C
  second : (∑ i, w i * a i ^ 2) ≤ B
  large : 2 ≤ C
  small : B ≤ 1
  lower : 1 ≤ C * B

theorem Parameters.b_nonneg (p : Parameters w a C B) : 0 ≤ B :=
  le_trans (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (sq_nonneg _)) p.second

theorem propensity_average_le (p : Parameters w a C B) (hm : ∀ v, v ∉ M → 2 ≤ degree E v) :
    (∑ x : V → I, (∏ v, w (x v)) * ∏ e ∈ E, (a (x e.1) * a (x e.2))) ≤
      C ^ (9 * (rank E + M.card)) * B ^ E.card := by
  let S := exceptional E M
  let F (v : V) := ∑ i, w i * a i ^ degree E v
  have hC : 1 ≤ C := le_trans (by norm_num) p.large
  have hC0 : 0 ≤ C := le_trans zero_le_one hC
  have hB := p.b_nonneg
  have hF (v : V) : 0 ≤ F v := sum_nonneg fun i _ =>
    mul_nonneg (p.nonneg i) (pow_nonneg (p.pos i) _)
  have hs : (∏ v ∈ S, F v) ≤ C ^ (6 * (rank E + M.card)) := by
    have h : (∏ v ∈ S, F v) ≤ ∏ v ∈ S, C ^ degree E v := by
      refine prod_le_prod₀ (fun v _ => hF v) fun v _ => ?_
      calc
        F v ≤ ∑ i, w i * C ^ degree E v := sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p.pos i) (p.bound i) _) (p.nonneg i)
        _ = C ^ degree E v := by rw [← sum_mul, p.total, one_mul]
    rw [prod_pow_eq_pow_sum] at h
    refine h.trans (pow_le_pow_right₀ hC ?_)
    rw [mul_add]
    exact exceptional_degrees hm
  have ht : (∏ v ∈ Sᶜ, F v) ≤ B ^ (Sᶜ).card := by
    rw [← prod_const]
    refine prod_le_prod₀ (fun v _ => hF v) fun v hv => ?_
    have hd : degree E v = 2 := by
      simp [S, exceptional] at hv
      exact hv.2
    unfold F
    rw [hd]
    exact p.second
  have he : E.card ≤ 3 * (rank E + M.card) + (Sᶜ).card := by
    rw [card_compl]
    have ht := exceptional_card hm
    unfold S
    unfold rank at ht ⊢
    omega
  calc
    _ = ∏ v, F v := by
      unfold F
      rw [Fintype.prod_sum (κ := fun _ => I)]
      refine sum_congr rfl fun x _ => ?_
      conv_rhs => rw [prod_mul_distrib]
      exact congrArg (fun u => (∏ v, w (x v)) * u) (prod_degrees E (a ∘ x))
    _ ≤ C ^ (6 * (rank E + M.card)) * B ^ (Sᶜ).card := by
      rw [← prod_mul_prod_compl S]
      exact mul_le_mul hs ht (prod_nonneg fun v _ => hF v) (by positivity)
    _ ≤ C ^ (6 * (rank E + M.card)) *
        ((C * B) ^ (3 * (rank E + M.card)) * B ^ (Sᶜ).card) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ p.lower)
    _ = C ^ (9 * (rank E + M.card)) * B ^ (3 * (rank E + M.card) + (Sᶜ).card) := by
      rw [mul_pow, show 9 * (rank E + M.card) =
        6 * (rank E + M.card) + 3 * (rank E + M.card) by omega, pow_add, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hB p.small he) (by positivity)


variable {n : ℕ}

/-- The law of the auxiliary propensities and signs on the vertices used in one embedding. -/
def average (w : I → ℝ) (F : (V → I) → (V → Bool) → ℝ) : ℝ :=
  ∑ x, (∏ v, w (x v)) * ((∑ z, F x z) / 2 ^ Fintype.card V)

/-- Pointwise upper bound after conditional averaging over edge indicators. -/
def EdgeBound (E : Finset (V × V)) (M : Finset V) (U : Finset (V × V))
    (a : I → ℝ) (C τ : ℝ) (n : ℕ) (F : (V → I) → (V → Bool) → ℝ) : Prop :=
  ∀ x z, |F x z| ≤ C * ∏ e ∈ E,
    (a (x e.1) * a (x e.2) / n * (1+C/n) * (if e.1 ∈ M ∨ e.2 ∈ M then C else 1) *
      (if e ∈ U then 1+τ*(vertexSign (z e.1)*vertexSign (z e.2)) else 1))

theorem sign_average (p : Parameters w a C B) (h : CutConnected univ E)
    (hu : U ⊆ E) (ht : |τ| ≤ 1) {F : (V → I) → (V → Bool) → ℝ}
    (hb : EdgeBound E M U a C τ n F) (x : V → I) :
    |(∑ z, F x z) / 2 ^ Fintype.card V| ≤
      (∏ e ∈ E, (a (x e.1) * a (x e.2))) *
        (C * (1+C/n)^E.card * C^(touched E M).card * 2^rank E / (n:ℝ)^E.card) := by
  let R : ℝ := C * ((∏ e ∈ E, (a (x e.1) * a (x e.2))) / (n:ℝ)^E.card *
    (1+C/n)^E.card * C^(touched E M).card)
  have hC : 0 ≤ C := le_trans (by norm_num) p.large
  have hp : 0 ≤ ∏ e ∈ E, a (x e.1) * a (x e.2) :=
    prod_nonneg fun _ _ => mul_nonneg (p.pos _) (p.pos _)
  have hR : 0 ≤ R := by unfold R; positivity
  let S (z : V → Bool) := ∏ e ∈ U, (1+τ*(vertexSign (z e.1)*vertexSign (z e.2)))
  have hz (z : V → Bool) : |F x z| ≤ R * S z := by
    refine (hb x z).trans_eq ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib, prod_div_distrib,
      prod_const, prod_const, ← prod_filter, ← prod_filter, prod_const,
      show E.filter (fun e => e ∈ U) = U by ext e; exact mem_filter.trans ⟨And.right, fun he => ⟨hu he, he⟩⟩,
      ← mul_assoc]
    rfl
  have hs : (∑ z, S z) / 2 ^ Fintype.card V ≤ 2 ^ rank E := by
    simpa only [card_univ, S, rank] using sign_average_le h hu ht
  rw [abs_div, abs_of_pos (show (0:ℝ) < 2 ^ Fintype.card V by positivity)]
  refine le_trans (div_le_div_of_nonneg_right
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z _ => hz z)) (by positivity)) ?_
  rw [← mul_sum, mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left hs hR)
  unfold R
  exact le_of_eq (by ring)

theorem average_le (p : Parameters w a C B) (h : CutConnected univ E)
    (hm : ∀ v, v ∉ M → 2 ≤ degree E v) (hu : U ⊆ E) (ht : |τ| ≤ 1)
    {F : (V → I) → (V → Bool) → ℝ} (hb : EdgeBound E M U a C τ n F) :
    |average w F| ≤ C ^ (9 * (rank E + M.card)) * B ^ E.card *
      (C * (1+C/n)^E.card * C^(touched E M).card * 2^rank E / (n:ℝ)^E.card) := by
  have hC : 0 ≤ C := le_trans (by norm_num) p.large
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (propensity_average_le p hm) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun x _ => ?_
  have hx : 0 ≤ ∏ v, w (x v) := prod_nonneg fun _ _ => p.nonneg _
  rw [abs_mul, abs_of_nonneg hx, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sign_average p h hu ht hb x) hx

end GraphClustering.Path.Pattern
end
