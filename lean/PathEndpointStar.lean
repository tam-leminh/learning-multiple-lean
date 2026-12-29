module

public import PathEndpointStep
public import LocalMarginalSplit

/-! The exact expectation of a test at two endpoints of one outside
star. The common latent label enters through a single second moment. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {ℓ n : ℕ} {V : Type} [Fintype V] [DecidableEq V]
  {η : Param ℓ} {δ R τ B : ℝ} {F : ℕ → ℕ → ℝ}

def bit (b : Bool) : ℕ := if b then 1 else 0

omit [Fintype V] [DecidableEq V] in
private def pick {i j : V} (hij : i ≠ j) : Bool ↪ V where
  toFun b := if b then i else j
  inj' := by
    intro a b
    cases a <;> cases b <;> simp [hij,hij.symm]

private def bits : (Bool × Bool) ≃ (Bool → Bool) where
  toFun p b := if b then p.1 else p.2
  invFun f := (f true,f false)
  left_inv _ := rfl
  right_inv f := by funext b; cases b <;> rfl

theorem independent_two (p : V → ℝ) {i j : V} (hij : i ≠ j) (F : ℕ → ℕ → ℝ) :
    (∑ u : V → Bool, (∏ v, coin (p v) (u v)) * F (bit (u i)) (bit (u j))) =
    linearPair (p i) (p j) F + p i * p j * cross F := by
  refine (sum_restrict (pick hij) (fun v => coin (p v)) (fun v => coin_total _)
    (fun b => F (bit (b true)) (bit (b false)))).trans ?_
  rw [← bits.sum_comp, Fintype.sum_prod_type]
  simp [bits, show pick hij true = i by rfl, show pick hij false = j by rfl, bit, coin, linearPair, cross]
  ring

theorem rate_avg [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (n : ℕ) (τ : ℝ) (b : Label ℓ) :
    ∑ a, labelWeight η a * (rate η τ b a / n) = η.2 b.1 / n := by
  simp only [← mul_div_assoc, ← sum_div]
  apply congrArg (· / (n : ℝ))
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j, (η.1 j * η.2 j) * (η.2 b.1 / mean η) := by
      apply sum_congr rfl
      intro j _
      cases h : b.2 <;> simp [labelWeight, rate, h] <;> ring
    _ = _ := by
      rw [← sum_mul]
      change mean η * _ = _
      rw [mul_div_cancel₀ _ (mean_pos hδ hη).ne']

theorem rate_range (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1) (a b : Label ℓ) :
    rate η τ a b ∈ Set.Icc (0:ℝ) (2*R^2/δ) := by
  let z (i : Fin 2) : Label ℓ := if i = 0 then a else b
  have h := Degree.rate_bounds hδ hη ht z (0,1)
  have he : edgeRate η τ z (0,1) = rate η τ a b / 2 := by
    simp [z,edgeRate,rate,div_div]
  rw [he, Set.mem_Icc, Nat.cast_ofNat] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

def cap (δ R : ℝ) := max (2 * R ^ 2 / δ) R

def step (n : ℕ) (η : Param ℓ) (τ : ℝ) (x : V → Label ℓ) (i j : V) (F : ℕ → ℕ → ℝ) :=
  ∑ u, starMass n η τ x u * F (bit (u i)) (bit (u j))

def both (n : ℕ) (η : Param ℓ) (τ : ℝ) (a b : Label ℓ) :=
  ∑ c, labelWeight η c * (rate η τ a c / n * (rate η τ b c / n))

theorem star_expansion [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (n : ℕ) (τ : ℝ) (x : V → Label ℓ) {i j : V} (hij : i ≠ j) (F : ℕ → ℕ → ℝ) :
    step n η τ x i j F =
    linearPair (η.2 (x i).1 / n) (η.2 (x j).1 / n) F +
      both n η τ (x i) (x j) * cross F := by
  unfold step starMass
  simp only [sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← mul_sum]
  have h (a : Label ℓ) := independent_two (fun v => rate η τ (x v) a / n) hij F
  simp only [h, linearPair, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul,
    rate_avg hδ hη, label_total hη, one_mul, both]

theorem both_range (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (n : ℕ) (a b : Label ℓ) :
    both n η τ a b ∈ Set.Icc (0:ℝ) ((cap δ R / n)^2) := by
  have h (u v : Label ℓ) := rate_range hδ hη ht u v
  have hl (u v : Label ℓ) : 0 ≤ rate η τ u v / n :=
    div_nonneg (h _ _).1 (Nat.cast_nonneg _)
  have hu (u v : Label ℓ) : rate η τ u v / n ≤ cap δ R / n :=
    div_le_div_of_nonneg_right ((h _ _).2.trans (le_max_left _ _)) (Nat.cast_nonneg _)
  have hw (u : Label ℓ) : 0 ≤ labelWeight η u :=
    div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)
  refine ⟨sum_nonneg fun c _ => mul_nonneg (hw c) (mul_nonneg (hl _ _) (hl _ _)), ?_⟩
  have hm (c : Label ℓ) : rate η τ a c / n * (rate η τ b c / n) ≤ (cap δ R / n)^2 := by
    rw [sq]
    exact mul_le_mul (hu _ _) (hu _ _) (hl _ _) ((hl a c).trans (hu a c))
  refine (sum_le_sum (s := univ) fun c _ => mul_le_mul_of_nonneg_left (hm c) (hw c)).trans_eq ?_
  rw [← sum_mul,label_total hη,one_mul]

omit [DecidableEq V] in
theorem starMass_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : cap δ R ≤ n) (x : V → Label ℓ) (u : V → Bool) : 0 ≤ starMass n η τ x u := by
  refine sum_nonneg fun a _ => mul_nonneg
    (div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)) (prod_nonneg ?_)
  intro i _
  have h := rate_range hδ hη ht (x i) a
  unfold coin
  split
  · exact div_nonneg h.1 (Nat.cast_nonneg _)
  · exact sub_nonneg.mpr (div_le_one_of_le₀ (h.2.trans ((le_max_left _ _).trans hn))
      (Nat.cast_nonneg _))

theorem starMass_sum (hη : InBox δ R η) (n : ℕ) (τ : ℝ) (x : V → Label ℓ) :
    ∑ u, starMass n η τ x u = 1 := by
  unfold starMass
  rw [sum_comm]
  simp only [← mul_sum, product_total (w := fun i => coin (_ / n)) (fun _ => coin_total _),
    mul_one, label_total hη]

/-- A single outside vertex has two dependent incidences. The expectation
of any bounded test differs by at most a constant times n⁻² from the
expectation for two independent Poisson increments with the same means. -/
theorem one_step [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : cap δ R ≤ n) (x : V → Label ℓ) {i j : V} (hij : i ≠ j)
    (hF : ∀ i j, |F i j| ≤ B) :
    |step n η τ x i j F - pair (η.2 (x i).1/n) (η.2 (x j).1/n) F| ≤
      16 * B * (cap δ R / n) ^ 2 := by
  have hlow (a : V) := div_nonneg (hδ.le.trans (hη.rate (x a).1))
    (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have hu (a : V) : η.2 (x a).1 / n ≤ cap δ R / n :=
    div_le_div_of_nonneg_right ((hη.rate_le _).trans (le_max_right _ _)) (Nat.cast_nonneg _)
  have hp := pair_linear (hlow i) (hlow j) (hu i) (hu j)
    ((hu i).trans (div_le_one_of_le₀ hn (Nat.cast_nonneg _))) hF
  obtain ⟨hl,hh⟩ := both_range hδ hη ht n (x i) (x j)
  rw [star_expansion hδ hη n τ x hij]
  apply (abs_sub_le _ (linearPair (η.2 (x i).1/n) (η.2 (x j).1/n) F) _).trans
  apply le_trans _ (show 4 * B * (cap δ R / n)^2 + 12 * B * (cap δ R / n)^2 =
    16 * B * (cap δ R / n)^2 by ring).le
  apply add_le_add _ (by rw [abs_sub_comm]; exact hp)
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg hl, mul_comm (4*B)]
  exact mul_le_mul hh (cross_bound hF) (abs_nonneg _) (sq_nonneg _)

end GraphClustering.Path.Endpoint
end

