module

public import PathEndpointPoisson

/-! Uniform errors for replacing rare Bernoulli increments by Poisson ones. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Degree GraphClustering.LocalLaw
open scoped Classical
namespace GraphClustering.Path.Endpoint

variable {p q B : ℝ} {f : ℕ → ℝ} {F : ℕ → ℕ → ℝ}

theorem P_linear (hp : 0 ≤ p) (hf : ∀ i, |f i| ≤ B) :
    |P p f - (f 0 + p * (f 1 - f 0))| ≤ 4 * B * p ^ 2 := by
  have hB := (abs_nonneg _).trans (hf 0)
  have h (i : ℕ) :
      |f i - (f 0 + i * (f 1 - f 0))| ≤ 4 * B * ((i:ℝ)^2 - i) := by
    by_cases hi : 2 ≤ i
    · have hi' : (2:ℝ) ≤ i := by exact_mod_cast hi
      have hn : 2 * ((i:ℝ) + 1) ≤ 4 * ((i:ℝ) ^ 2 - i) := by nlinarith
      rw [← sub_sub]
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg i : 0 ≤ (i:ℝ))]
      apply (add_le_add ((abs_sub _ _).trans (add_le_add (hf i) (hf 0)))
        (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hf 1) (hf 0)))
        (Nat.cast_nonneg i))).trans
      linarith only [mul_le_mul_of_nonneg_left hn hB]
    · have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl|rfl <;> simp
  have h₂ := ((phi_second_hasSum p).sub (phi_first_hasSum p)).mul_left (4 * B)
  rw [add_sub_cancel_left] at h₂
  have h₁ := ((phi_hasSum p).mul_right (f 0)).add ((phi_first_hasSum p).mul_right (f 1 - f 0))
  rw [one_mul] at h₁
  have h₀ := (summable_P hp hf).hasSum.sub h₁
  have hstep (i : ℕ) : |phi p i * f i - (phi p i * f 0 + i * phi p i * (f 1 - f 0))| ≤
      4 * B * ((i:ℝ)^2 * phi p i - i * phi p i) := by
    rw [show phi p i * f i - (phi p i * f 0 + i * phi p i * (f 1 - f 0)) =
      phi p i * (f i - (f 0 + i * (f 1 - f 0))) by ring, abs_mul, abs_of_nonneg (phi_nn hp i)]
    exact (mul_le_mul_of_nonneg_left (h i) (phi_nn hp i)).trans_eq (by ring)
  exact abs_le.mpr ⟨neg_le.mp (hasSum_le (fun i => (neg_le_abs _).trans (hstep i)) h₀.neg h₂),
    hasSum_le (fun i => (le_abs_self _).trans (hstep i)) h₀ h₂⟩

def pair (p q : ℝ) (F : ℕ → ℕ → ℝ) := P p (fun i => P q (F i))

theorem pair_bound (hp : 0 ≤ p) (hq : 0 ≤ q) (hF : ∀ i j, |F i j| ≤ B) :
    |pair p q F| ≤ B := P_bound hp fun i => P_bound hq (hF i)

theorem pair_add {r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hF : ∀ i j, |F i j| ≤ B) :
    pair (p + r) (q + s) F =
      pair p q (fun i j => pair r s (fun a b => F (i+a) (j+b))) := by
  unfold pair
  rw [P_add hp hr (fun i => P_bound (add_nonneg hq hs) (hF i))]
  apply congrArg (P p)
  funext i
  have h (a : ℕ) := P_add hq hs (hF (i+a))
  simp only [h]
  exact P_comm hr hq (fun a j => P_bound hs fun b => hF (i+a) (j+b))

def linearPair (p q : ℝ) (F : ℕ → ℕ → ℝ) :=
  F 0 0 + p * (F 1 0 - F 0 0) + q * (F 0 1 - F 0 0)

def cross (F : ℕ → ℕ → ℝ) := F 1 1 - F 1 0 - (F 0 1 - F 0 0)

theorem cross_bound (hF : ∀ i j, |F i j| ≤ B) : |cross F| ≤ 4 * B := by
  unfold cross
  apply (abs_sub _ _).trans
  apply (add_le_add ((abs_sub _ _).trans (add_le_add (hF 1 1) (hF 1 0)))
    ((abs_sub _ _).trans (add_le_add (hF 0 1) (hF 0 0)))).trans_eq
  ring

theorem pair_linear {r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ r) (hq' : q ≤ r)
    (hp1 : p ≤ 1) (hF : ∀ i j, |F i j| ≤ B) :
    |pair p q F - linearPair p q F| ≤ 12 * B * r ^ 2 := by
  have hB := (abs_nonneg _).trans (hF 0 0)
  have hr := hp.trans hp'
  let s (i : ℕ) := P q (F i)
  let t (i : ℕ) := F i 0 + q * (F i 1 - F i 0)
  have h (i : ℕ) : |s i - t i| ≤ 4 * B * r ^ 2 :=
    (P_linear hq (hF i)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hq' 2) (by positivity))
  have h₁ : |pair p q F - (s 0 + p * (s 1 - s 0))| ≤ 4 * B * r ^ 2 :=
    (P_linear hp (fun i => P_bound hq (hF i))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hp' 2) (by positivity))
  have h₂ : |s 0 + p * (s 1 - s 0) - (t 0 + p * (t 1 - t 0))| ≤ 4 * B * r ^ 2 := by
    rw [show s 0 + p * (s 1 - s 0) - (t 0 + p * (t 1 - t 0)) =
      (1-p) * (s 0 - t 0) + p * (s 1 - t 1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hp1),abs_of_nonneg hp]
    exact (add_le_add (mul_le_mul_of_nonneg_left (h 0) (sub_nonneg.mpr hp1))
      (mul_le_mul_of_nonneg_left (h 1) hp)).trans_eq (by ring)
  have h₃ : |t 0 + p * (t 1 - t 0) - linearPair p q F| ≤ 4 * B * r ^ 2 := by
    rw [show t 0 + p * (t 1 - t 0) - linearPair p q F = p*q*cross F by unfold t linearPair cross; ring,
        abs_mul,abs_of_nonneg (mul_nonneg hp hq),mul_comm (4*B),sq]
    exact mul_le_mul (mul_le_mul hp' hq' hq hr) (cross_bound hF) (abs_nonneg _) (by positivity)
  exact ((abs_sub_le _ _ _).trans (add_le_add h₁
    ((abs_sub_le _ _ _).trans (add_le_add h₂ h₃)))).trans_eq (by ring)

theorem pair_dummy {r : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ r) (hq' : q ≤ r)
    (hp1 : p ≤ 1) (hF : ∀ i j, |F i j| ≤ B) :
    |F 0 0 - pair p q F| ≤ 16 * B * r ^ 2 + 4 * B * r := by
  have hB := (abs_nonneg _).trans (hF 0 0)
  have h₁ : |linearPair p q F - F 0 0| ≤ 4 * B * r := by
    rw [linearPair, show ∀ a b c : ℝ, a + b + c - a = b + c by intros; ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hq]
    have h (i j : ℕ) : |F i j - F 0 0| ≤ B + B :=
      (abs_sub _ _).trans (add_le_add (hF i j) (hF 0 0))
    have hr := hp.trans hp'
    exact (add_le_add (mul_le_mul hp' (h 1 0) (abs_nonneg _) hr)
      (mul_le_mul hq' (h 0 1) (abs_nonneg _) hr)).trans_eq (by ring)
  rw [abs_sub_comm]
  apply (abs_sub_le _ _ _).trans
  exact add_le_add ((pair_linear hp hq hp' hq' hp1 hF).trans
    (by linarith only [mul_nonneg hB (sq_nonneg r)])) h₁

end GraphClustering.Path.Endpoint
end

