module

public import PathMatrix
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Appendix N, Lean Lemma 18, Step 7. Exact conditional expectations for
independent uniform colors on a fixed weighted graph. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Path.Color

open Finset

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]

def avg (f : X → ℝ) : ℝ := (∑ x, f x) / Fintype.card X

theorem avg_equiv (e : X ≃ Y) (f : Y → ℝ) : avg (fun x => f (e x)) = avg f := by
  unfold avg
  rw [Fintype.card_congr e, Fintype.sum_equiv e _ f (fun _ => rfl)]

theorem avg_const [Nonempty X] (z : ℝ) : avg (fun _ : X => z) = z := by
  unfold avg
  rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel_left₀]
  exact_mod_cast Fintype.card_ne_zero

theorem avg_sum (f : X → Y → ℝ) :
    avg (fun x => ∑ y, f x y) = ∑ y, avg (fun x => f x y) := by
  simp only [avg, div_eq_mul_inv, ← sum_mul]
  rw [sum_comm]

theorem avg_prod (f : X × Y → ℝ) :
    avg f = avg (fun x => avg (fun y => f (x,y))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, div_eq_mul_inv,
    mul_inv, ← sum_mul]
  ring

theorem avg_mul (f : X → ℝ) (z : ℝ) : avg (fun x => f x * z) = avg f * z := by
  unfold avg
  rw [← sum_mul]
  ring

theorem avg_mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => h x) (Nat.cast_nonneg _)

/-- A restriction of iid uniform draws along an injection is again iid
uniform. The unused coordinates form an independent Cartesian factor. -/
theorem avg_restrict [DecidableEq X] [DecidableEq Y] [Nonempty Z]
    (p : X → Y) (hp : Function.Injective p) (f : (X → Z) → ℝ) :
    avg (fun c : Y → Z => f (c ∘ p)) = avg f := by
  classical
  let e := (Equiv.ofInjective p hp).symm.arrowCongr (Equiv.refl Z)
  let a := Equiv.piEquivPiSubtypeProd (fun y => y ∈ Set.range p) (fun _ => Z)
  let b := a.trans (e.prodCongr (Equiv.refl _))
  change avg (fun c => f (b c).1) = _
  rw [avg_equiv b (fun u => f u.1), avg_prod]
  simp only [avg_const]

variable {n j : ℕ}

abbrev Coloring (n j : ℕ) := Fin n → Fin (j+1)

/-- Colorful probability for a path of j edges and j+1 distinct vertices. -/
def rho (j : ℕ) : ℝ := (j+1).factorial / ((j:ℝ)+1) ^ (j+1)

theorem rho_pos (j : ℕ) : 0 < rho j := by
  have := Nat.factorial_pos (j+1)
  unfold rho
  positivity

theorem rho_inv_le (j : ℕ) : (rho j)⁻¹ ≤ Real.exp (j+1) := by
  rw [rho, inv_div]
  exact Real.pow_div_factorial_le_exp _ (by positivity) _

theorem colorful_probability (p : Fin (j+1) → Fin n) (hp : Function.Injective p) :
    avg (fun c : Coloring n j => if Function.Injective (c ∘ p) then 1 else 0) = rho j := by
  classical
  let I := Fin (j+1)
  let P := fun g : I → I => Function.Injective g
  let f := fun g : I → I => if P g then (1 : ℝ) else 0
  let e : {g // P g} ≃ (I ↪ I) :=
    ⟨fun g => ⟨g.val,g.property⟩, fun g => ⟨g,g.injective⟩, fun _ => rfl, fun _ => rfl⟩
  have hc : Fintype.card {g // P g} = (j+1).factorial := by
    rw [Fintype.card_congr e, Fintype.card_embedding_eq, Nat.descFactorial_self,
      Fintype.card_fin]
  have hs : ∑ g, f g = ((j+1).factorial : ℝ) := by
    rw [← Fintype.sum_subtype_add_sum_subtype P f]
    have hyes : ∀ g : {g // P g}, f g = 1 := fun g => ite_eq_left g.property
    have hno : ∀ g : {g // ¬P g}, f g = 0 := fun g => ite_eq_right g.property
    simp only [hyes, hno, sum_const, card_univ, hc, nsmul_eq_mul, mul_one, mul_zero, add_zero]
  change avg (fun c : Fin n → I => f (c ∘ p)) = _
  rw [avg_restrict p hp f, avg, hs, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, rho]

/-- Colorful paths are simple automatically. The same coloring is used for
all starts, endpoints and directions. -/
def colorful (W : Mat n) (c : Coloring n j) (v w : Fin n) : ℝ :=
  ∑ p : Fin (j+1) → Fin n,
    if Function.Injective (c ∘ p) ∧ p 0 = v ∧ p (Fin.last j) = w then product W p else 0

def estimate (W : Mat n) (c : Coloring n j) (v w : Fin n) : ℝ :=
  colorful W c v w / rho j

theorem estimate_symm {W : Mat n} (h : W.IsSymm) (c : Coloring n j) (v w : Fin n) :
    estimate W c w v = estimate W c v w := by
  unfold estimate colorful
  congr 1
  apply Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl (Fin n)))
  intro p
  have hinj : Function.Injective (c ∘ (p ∘ Fin.rev)) ↔ Function.Injective (c ∘ p) := by
    refine ⟨fun hp i k hik => ?_, fun hp => hp.comp Fin.rev_injective⟩
    have he := @hp i.rev k.rev (by simpa using hik)
    exact Fin.rev_injective he
  change (if _ then _ else _) =
    if Function.Injective (c ∘ (p ∘ Fin.rev)) ∧ (p ∘ Fin.rev) 0 = v ∧
      (p ∘ Fin.rev) (Fin.last j) = w then product W (p ∘ Fin.rev) else 0
  simp only [product_reverse h, hinj, Function.comp_apply, Fin.rev_zero, Fin.rev_last,
    and_comm (a := p (Fin.last j) = v)]

theorem estimate_unbiased (W : Mat n) (j : ℕ) (v w : Fin n) :
    avg (fun c : Coloring n j => estimate W c v w) = coefficient W j v w := by
  have hu : avg (fun c : Coloring n j => colorful W c v w) = coefficient W j v w * rho j := by
    unfold colorful coefficient
    rw [avg_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    by_cases h : Function.Injective p ∧ p 0 = v ∧ p (Fin.last j) = w
    · simp only [h.2.1, h.2.2, and_true, ite_eq_left h.1]
      rw [← colorful_probability p h.1, mul_comm, ← avg_mul]
      simp only [ite_mul, one_mul, zero_mul]
    · have hf (c : Coloring n j) :
          ¬(Function.Injective (c ∘ p) ∧ p 0 = v ∧ p (Fin.last j) = w) :=
        fun hc => h ⟨hc.1.of_comp, hc.2⟩
      simp only [ite_eq_right h, ite_eq_right (hf _), avg_const, zero_mul]
  simp only [estimate, div_eq_mul_inv, avg_mul, hu, mul_inv_cancel_right₀ (rho_pos j).ne']

end GraphClustering.Path.Color
end
