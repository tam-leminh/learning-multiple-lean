module

public import PathEndpointStar

/-! Accumulation of two-coordinate errors across independent draws,
including the missing draws corresponding to vertices on the path. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {p q B C D : ℝ} {F : ℕ → ℕ → ℝ}

def shift (F : ℕ → ℕ → ℝ) (a b i j : ℕ) := F (a+i) (b+j)

def future (p q : ℝ) (k : ℕ) (F : ℕ → ℕ → ℝ) (a b : ℕ) :=
  pair (k*p) (k*q) (shift F a b)

theorem future_bound (hp : 0 ≤ p) (hq : 0 ≤ q) (k : ℕ) (hF : ∀ i j, |F i j| ≤ B) :
    ∀ a b, |future p q k F a b| ≤ B :=
  fun _ _ => pair_bound (by positivity) (by positivity) (fun _ _ => hF _ _)

theorem future_succ (hp : 0 ≤ p) (hq : 0 ≤ q) (k : ℕ) (hF : ∀ i j, |F i j| ≤ B) :
    pair ((k+1 : ℕ)*p) ((k+1 : ℕ)*q) F = pair p q (future p q k F) := by
  rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul, add_comm _ p, add_comm _ q]
  exact pair_add hp hq (by positivity) (by positivity) hF

private theorem missing_draws (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hd : ∀ G : ℕ → ℕ → ℝ, (∀ i j, |G i j| ≤ B) → |G 0 0 - pair p q G| ≤ D)
    (m : ℕ) (hF : ∀ i j, |F i j| ≤ B) :
    |F 0 0 - pair (m*p) (m*q) F| ≤ m * D := by
  induction m with
  | zero => simp [pair,P_zero]
  | succ m ih =>
    have h := hd _ (future_bound hp hq m hF)
    have he : future p q m F 0 0 = pair (m*p) (m*q) F := by
      rw [future, show shift F 0 0 = F by funext i j; simp [shift]]
    rw [he] at h
    rw [future_succ hp hq m hF, Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add ih h)

variable {A : Type} [Fintype A] (w : A → ℝ) (s t : A → ℕ)

/-- Finite expectation of a test of both coordinate sums. -/
def draws (N : ℕ) (F : ℕ → ℕ → ℝ) :=
  ∑ u : Fin N → A, (∏ j, w (u j)) * F (∑ j, s (u j)) (∑ j, t (u j))

theorem draws_succ (N : ℕ) (F : ℕ → ℕ → ℝ) :
    draws w s t (N+1) F =
      ∑ a, w a * draws w s t N (shift F (s a) (t a)) := by
  rw [draws, ← (Fin.consEquiv (fun _ : Fin (N + 1) => A)).sum_comp, Fintype.sum_prod_type]
  simp only [draws, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.consEquiv, Equiv.coe_fn_mk,
    Fin.cons_zero, Fin.cons_succ, shift, mul_sum, mul_assoc]

/-- Accumulate the one-step error C over N independent draws. For each
of the m omitted rows, the two Poisson coordinates still receive increments
and their joint contribution to the bound is D. -/
theorem tensorize (hw : ∀ a, 0 ≤ w a) (hw₁ : ∑ a, w a = 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hc : ∀ G : ℕ → ℕ → ℝ, (∀ i j, |G i j| ≤ B) →
      |(∑ a, w a * G (s a) (t a)) - pair p q G| ≤ C)
    (hd : ∀ G : ℕ → ℕ → ℝ, (∀ i j, |G i j| ≤ B) → |G 0 0 - pair p q G| ≤ D)
    (N m : ℕ) (hF : ∀ i j, |F i j| ≤ B) :
    |draws w s t N F - pair ((N+m:ℕ)*p) ((N+m:ℕ)*q) F| ≤ N*C + m*D := by
  induction N generalizing F with
  | zero =>
    simpa [draws] using missing_draws hp hq hd m hF
  | succ N ih =>
    rw [draws_succ, Nat.succ_add, future_succ hp hq (N+m) hF]
    have h₁ := hc _ (future_bound hp hq (N+m) hF)
    refine ((abs_sub_le _ _ _).trans (add_le_add ?_ h₁)).trans_eq
      (show N*C + m*D + C = _ by push_cast; ring)
    rw [← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a, w a * (N*C + m*D) := by
        refine sum_le_sum fun a _ => ?_
        rw [← mul_sub, abs_mul, abs_of_nonneg (hw a)]
        exact mul_le_mul_of_nonneg_left (ih (F := shift F (s a) (t a))
          (fun _ _ => hF _ _)) (hw a)
      _ = _ := by rw [← sum_mul,hw₁,one_mul]

end GraphClustering.Path.Endpoint
end

