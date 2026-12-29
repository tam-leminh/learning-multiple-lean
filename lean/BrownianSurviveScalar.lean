module

public import Lemma16Second

/-! Scalar moment estimates for a falling fourth-root boundary. A finite
prefix uses the trivial survival bound, and the remaining expected boundary
decrease is small because the weights in Lemma 16(ii) are summable. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.BrownianSurvive


open Real BrownianBelow

variable {a b c C K : ℝ} {n i N : ℕ}

def charge (a b K : ℝ) (N i : ℕ) : ℝ :=
  if i < N then a * (root (i+1)-root i) else a * K * (1+b) * weight i

theorem charge_nonneg (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 < K) (N i : ℕ) :
    0 ≤ charge a b K N i := by
  unfold charge
  split
  · exact mul_nonneg ha.le (sub_nonneg.mpr (root_mono (Nat.le_succ _)))
  · exact mul_nonneg (by positivity) (weight_nonneg _)

theorem charge_le (ha : 0 < a) (hb : 0 ≤ b) (hK : 0 < K) (N n : ℕ) :
    ∑ i ∈ range n, charge a b K N i ≤
      a * root N + a * K * (1+b) * ∑' i, weight (i+N) := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_left n N))
    (fun i _ _ => charge_nonneg ha hb hK N i)).trans ?_
  rw [sum_range_add]
  apply add_le_add
  · have he : ∑ i ∈ range N, charge a b K N i =
        ∑ i ∈ range N, a * (root (i+1)-root i) := by
      apply sum_congr rfl
      intro i hi
      rw [charge,ite_eq_left (mem_range.mp hi)]
    rw [he,← mul_sum,sum_range_sub,root_zero,sub_zero]
  · have he : ∑ i ∈ range n, charge a b K N (N+i) =
        ∑ i ∈ range n, a * K * (1+b) * weight (i+N) := by
      apply sum_congr rfl
      intro i _
      rw [charge,ite_eq_right (by omega),add_comm N]
    rw [he,← mul_sum]
    exact mul_le_mul_of_nonneg_left (((summable_nat_add_iff N).mpr weight_summable).sum_le_tsum
      (range n) (fun i _ => weight_nonneg _)) (by positivity)

theorem charge_budget (ha : 0 < a) (hK : 0 < K) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ≥ b₀, ∃ N : ℕ, ∀ n : ℕ,
      ∑ i ∈ range n, charge a b K N i ≤ b/2 := by
  have ht := (tendsto_sum_nat_add weight).const_mul (a*K)
  rw [mul_zero] at ht
  obtain ⟨N,hN⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)).exists
  have hr := root_nonneg N
  refine ⟨1 + 4 * a * root N, by positivity, ?_⟩
  intro b hb
  have hb' : 0 ≤ b := le_trans (by positivity) hb
  refine ⟨N, fun n => (charge_le ha hb' hK N n).trans ?_⟩
  linarith only [hb,mul_le_mul_of_nonneg_right hN.le (by positivity : 0 ≤ 1+b)]

theorem charge_cover (ha : 0 < a) (N : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hp' : p ≤ 1) (h : size i * p ≤ K * (1+b)) :
    a * (root (i+1) - root i) * p ≤ charge a b K N i := by
  unfold charge
  split
  · exact mul_le_of_le_one_right (mul_nonneg ha.le
      (sub_nonneg.mpr (root_mono (Nat.le_succ _)))) hp'
  · have ht := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (root_step i) ha.le) hp
    linarith only [ht,mul_le_mul_of_nonneg_left h (mul_nonneg ha.le (weight_nonneg i))]

theorem size_sum (n : ℕ) : ∑ i ∈ range n, 1 / size i ≤ 2 * √(n:ℝ) := by
  let f := fun i : ℕ => √(i:ℝ)
  have he : 2 * √(n:ℝ) = ∑ i ∈ range n, 2 * (f (i+1)-f i) := by
    rw [← mul_sum,sum_range_sub]
    simp [f]
  rw [he]
  apply sum_le_sum
  intro i _
  have hs : size i = f (i+1) := by simp [size,f]
  have hp : 0 < f (i+1) := hs ▸ size_pos i
  have ht : f i ^ 2 = (i:ℝ) := sq_sqrt (by positivity)
  have ht' : f (i+1)^2 = (i:ℝ)+1 := by rw [← hs,size,sq_sqrt (by positivity)]
  rw [hs,div_le_iff₀ hp]
  linarith only [ht,ht',sq_nonneg (f (i+1)-f i)]

/-- Two stopped moments control the survival probability. -/
theorem moment_lower (ha : 0 < a) (hK : 0 < K) (C : ℝ) :
    ∃ b₀ : ℝ, 0 < b₀ ∧ ∀ b ≥ b₀, ∃ d : ℝ, 0 < d ∧
      ∀ (n : ℕ) (p D H : ℕ → ℝ), 0 < n → D 0 = b → H 0 = b^2 →
      (∀ i < n, 0 ≤ p i ∧ p i ≤ 1 ∧ size i * p i ≤ K * (1+b)) →
      (∀ i < n, D i - D (i+1) ≤ a * (root (i+1)-root i) * p i) →
      (∀ i < n, H (i+1) - H i ≤ C * p i) →
      (∀ r : ℝ, 2 * r * D n ≤ r^2 * p n + H n) →
      d / √(n:ℝ) ≤ p n := by
  obtain ⟨b₀,hb₀,hu⟩ := charge_budget ha hK
  refine ⟨b₀,hb₀,?_⟩
  intro b hb
  have hb' := hb₀.trans_le hb
  let L := b^2 + 2*|C| * K*(1+b)
  have hL : 0 < L := by unfold L; positivity
  refine ⟨b^2/(4*L),by positivity,?_⟩
  intro n p D H hn hd hh hp hd' hh' hc
  obtain ⟨N,hN⟩ := hu b hb
  have hl : b/2 ≤ D n := by
    have hs : ∑ i ∈ range n, (D i-D (i+1)) ≤ b/2 := by
      refine le_trans (sum_le_sum ?_) (hN n)
      intro i hi
      obtain ⟨h₁,h₂,h₃⟩ := hp i (mem_range.mp hi)
      exact (hd' i (mem_range.mp hi)).trans (charge_cover ha N h₁ h₂ h₃)
    rw [sum_range_sub',hd] at hs
    linarith
  have hi : H n ≤ L * √(n:ℝ) := by
    have hs : ∑ i ∈ range n, (H (i+1) - H i) ≤ |C| * K*(1+b) * (2 * √(n:ℝ)) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (size_sum n) (by positivity))
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨h₁,_,h₃⟩ := hp i (mem_range.mp hi)
      refine (hh' i (mem_range.mp hi)).trans ?_
      rw [← mul_div_assoc,mul_one,le_div_iff₀ (size_pos i)]
      have ht := mul_le_mul_of_nonneg_right (le_abs_self C)
        (mul_nonneg h₁ (size_pos i).le)
      linarith only [ht,mul_le_mul_of_nonneg_left h₃ (abs_nonneg C)]
    rw [sum_range_sub,hh] at hs
    have h1 : 1 ≤ √(n:ℝ) := by
      simpa using sqrt_le_sqrt (show 1 ≤ (n:ℝ) by exact_mod_cast hn)
    unfold L
    linarith only [hs,le_mul_of_one_le_right (sq_nonneg b) h1]
  have hs : 0 < √(n:ℝ) := by positivity
  have hc' := hc (2 * L * √(n:ℝ)/b)
  field_simp at hc' ⊢
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 4*L*√(n:ℝ)*b by positivity)
  have ht := mul_le_mul_of_nonneg_right hi (sq_nonneg b)
  apply le_of_mul_le_mul_left _ (mul_pos hL hs)
  linarith only [hc',hm,ht]

end GraphClustering.BrownianSurvive
end
