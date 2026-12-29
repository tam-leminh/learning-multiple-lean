module

public import PairHistogram

/-! The multinomial mode and comparison of shorter samples with the full sample. -/

@[expose] public section
noncomputable section
open Finset Fintype Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {C I J : Type} [Fintype C] [Fintype I] [Fintype J]
variable {s l : ℕ} {h N : C → ℕ} {a : C → ℝ}


def emp (l : ℕ) (N : C → ℕ) (c : C) : ℝ := N c / (l : ℝ)

omit [Fintype C] in
theorem emp_nonneg (l : ℕ) (N : C → ℕ) (c : C) : 0 ≤ emp l N c := by
  unfold emp; positivity

theorem emp_sum (hl : 0 < l) (hN : ∑ c, N c = l) : ∑ c, emp l N c = 1 := by
  simp only [emp,← sum_div,← Nat.cast_sum,hN]
  exact div_self (by positivity)

def term (n j : ℕ) : ℝ := n^j / (j.factorial : ℝ)

theorem term_nonneg (n j : ℕ) : 0 ≤ term n j := by unfold term; positivity

theorem term_succ (n j : ℕ) :
    term n (j+1) = term n j * (n/(j+1:ℝ)) := by
  rw [term,term,Nat.factorial_succ,pow_succ]
  push_cast
  rw [div_mul_div_comm,mul_comm ((j:ℝ)+1)]

theorem term_peak (n j : ℕ) : term n j ≤ term n n := by
  rcases le_total j n with h|h
  · induction h using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ k hk ih =>
      refine le_trans ?_ ih
      rw [term_succ]
      exact le_mul_of_one_le_right (term_nonneg _ _)
        ((one_le_div (by positivity)).mpr (by exact_mod_cast hk))
  · induction j,h using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      rw [term_succ]
      exact (mul_le_of_le_one_right (term_nonneg _ _)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.le_succ_of_le hk))).trans ih

theorem emp_atom (l : ℕ) (N : C → ℕ) (ht : ∑ c, h c = s) :
    atom (emp l N) s h = s.factorial / (l:ℝ)^s * ∏ c, term (N c) (h c) := by
  simp only [atom,emp,term,ways,Nat.cast_prod,div_pow,prod_div_distrib,
    prod_pow_eq_pow_sum,ht]
  ring

theorem emp_mode (hN : ∑ c, N c = l) (hh : ∑ c, h c = l) :
    atom (emp l N) l h ≤ atom (emp l N) l N := by
  rw [emp_atom _ _ hh,emp_atom _ _ hN]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => term_nonneg _ _)
    (fun _ _ => term_peak _ _)) (by positivity)

def bump (c : C) (i : C) : ℕ := if c = i then 1 else 0

theorem bump_sum (c : C) : ∑ i, bump c i = 1 := by simp [bump]

theorem atom_succ (a : C → ℝ) (s : ℕ) (h : C → ℕ) (c : C) :
    atom a (s+1) (h + bump c) =
      atom a s h * ((s+1:ℝ) * a c / (h c + 1:ℝ)) := by
  have hf (i : C) : (h i + bump c i).factorial =
      (if c = i then h i+1 else 1) * (h i).factorial := by
    unfold bump; split <;> simp [Nat.factorial_succ]
  have hp (i : C) : a i ^ bump c i = if c = i then a i else 1 := by
    unfold bump; split <;> simp
  simp only [atom,ways,Pi.add_apply,hf,pow_add,hp,prod_mul_distrib,
    Fintype.prod_ite_eq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  simp only [div_eq_mul_inv,mul_inv]
  ring

def cubic (s : ℕ) := (s+1:ℝ)*(s+2:ℝ)*(s+3:ℝ)

theorem cubic_pos (s : ℕ) : 0 < cubic s := by unfold cubic; positivity

theorem improve (hc : Fintype.card C = 4) (ha : ∀ c, 0 ≤ a c)
    (h₁ : ∑ c, a c = 1) (hs : ∑ c, h c = s) :
    ∃ i, cubic s * atom a s h ≤ cubic (s+1) * atom a (s+1) (h+bump i) := by
  have hi : ∃ i, (h i:ℝ)+1 ≤ (s+4:ℝ)*a i := by
    by_contra! hn
    have hh := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr
      (Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card C))) (fun i _ => hn i)
    rw [← mul_sum,h₁,sum_add_distrib,← Nat.cast_sum,hs,sum_const,card_univ,hc,
      nsmul_eq_mul] at hh
    norm_num at hh
  obtain ⟨i,hi⟩ := hi
  refine ⟨i,?_⟩
  rw [atom_succ,cubic,cubic]
  push_cast
  have h₀ := atom_nonneg ha s h
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hi
    (show 0 ≤ ((s:ℝ)+2)*(s+3:ℝ)*atom a s h by positivity)]

theorem shorter (hc : Fintype.card C = 4) (hl : 0 < l) (hN : ∑ c, N c = l)
    (hs : s ≤ l) (hh : ∑ c, h c = s) :
    cubic s * atom (emp l N) s h ≤ cubic l * atom (emp l N) l N := by
  induction hs using Nat.decreasingInduction generalizing h with
  | self =>
    exact mul_le_mul_of_nonneg_left (emp_mode hN hh) (cubic_pos _).le
  | of_succ k _ ih =>
    obtain ⟨i,hi⟩ := improve hc (emp_nonneg l N) (emp_sum hl hN) hh
    exact hi.trans (ih (by simp only [Pi.add_apply,sum_add_distrib,hh,bump_sum]))

theorem short_bound (hc : Fintype.card C = 4) (hl : 0 < l) (hN : ∑ c, N c = l)
    (hs : s ≤ l) (hh : ∑ c, h c = s) :
    (s+1:ℝ)^3 * atom (emp l N) s h ≤ cubic l * atom (emp l N) l N := by
  refine le_trans ?_ (shorter hc hl hN hs hh)
  apply mul_le_mul_of_nonneg_right _ (atom_nonneg (emp_nonneg _ _) _ _)
  rw [cubic,pow_succ,sq]
  gcongr <;> norm_num

end GraphClustering.PairCount
end
