module

public import PropOneNullOverlap

/-! An elementary overlap inequality for arbitrary unnormalised sign weights. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


private def orient (s t : Spins n) : ℝ := if 0 ≤ dot s t then 1 else -1

private theorem orient_dot (s t : Spins n) : orient s t * dot s t = |dot s t| := by
  unfold orient
  split
  · rename_i h
    rw [abs_of_nonneg h,one_mul]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

private theorem orient_abs (s t : Spins n) : |orient s t| = 1 := by
  unfold orient
  split <;> simp

private def vec (l : Spins n → ℝ) (a : Spins n) (i : Fin n) :=
  ∑ s, l s * orient s a * bit (s i)

private theorem vec_dot (l : Spins n → ℝ) (a : Spins n) :
    ∑ i, vec l a i * bit (a i) = (∑ s, l s * overlap s a) * n := by
  by_cases hn : n = 0
  · subst n
    simp
  simp only [vec,sum_mul,mul_assoc,overlap,div_mul_cancel₀ _ (show (n:ℝ) ≠ 0 by exact_mod_cast hn)]
  rw [sum_comm]
  exact sum_congr rfl fun s _ => by
    rw [← mul_sum,← mul_sum,← dot,orient_dot]

private theorem vec_sq (l : Spins n → ℝ) (a : Spins n) :
    ∑ i, vec l a i ^ 2 =
      ∑ s, ∑ t, l s*l t * (orient s a * orient t a * dot s t) := by
  simp only [vec,sq,sum_mul,mul_sum,dot]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun t _ => sum_congr rfl fun i _ => by ring

private theorem orient_bound {s t a : Spins n} :
    orient s a * orient t a * dot s t ≤
      ε^2 * n + (if ε^2 < overlap s t then 1 else 0) * n := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul,orient_abs,orient_abs,one_mul,one_mul]
  by_cases h : ε^2 < overlap s t
  · rw [ite_eq_left h,one_mul]
    exact (abs_dot_le s t).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right h,zero_mul,add_zero]
  by_cases hn : n = 0
  · subst n
    simpa using abs_dot_le s t
  exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp (le_of_not_gt h)

def tailMass {R : Type} [Mul R] [AddCommMonoid R] (l : Spins n → R) (e : ℝ) : R :=
  ∑ s, ∑ t, if e < overlap s t then l s * l t else 0

private theorem vec_bound (l : Spins n → ℝ) (hl : ∀ s, 0 ≤ l s) (a : Spins n) :
    ∑ i, vec l a i ^ 2 ≤ ((ε * ∑ s, l s)^2 + tailMass l (ε^2)) * n := by
  rw [vec_sq,mul_pow,sq (∑ s, l s),tailMass]
  simp only [sum_mul,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => sum_le_sum fun t _ => ?_
  have hu := mul_le_mul_of_nonneg_left (orient_bound (ε := ε) (a := a) (s := s) (t := t))
    (mul_nonneg (hl s) (hl t))
  refine hu.trans_eq ?_
  split <;> ring

private theorem overlap_sq_le (hn : 0 < n) (l : Spins n → ℝ) (hl : ∀ s, 0 ≤ l s) (a : Spins n) :
    (∑ s, l s * overlap s a)^2 ≤ (ε * ∑ s, l s)^2 + tailMass l (ε^2) := by
  have hh := sum_mul_sq_le_sq_mul_sq univ (vec l a) (fun i => bit (a i))
  rw [vec_dot,mul_pow] at hh
  simp only [bit_sq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hh
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (n:ℝ)^2 by positivity)
  exact hh.trans ((mul_le_mul_of_nonneg_right (vec_bound (ε := ε) l hl a)
    (Nat.cast_nonneg n)).trans_eq (by ring))

theorem gram_real (hn : 0 < n) (he : 0 < ε) (l : Spins n → ℝ) (hl : ∀ s, 0 ≤ l s)
    (a : Spins n) :
    ∑ s, l s * overlap s a ≤ ε * ∑ s, l s + ε + ε⁻¹ * tailMass l (ε^2) := by
  have hm : 0 ≤ tailMass l (ε^2) := by
    exact sum_nonneg fun s _ => sum_nonneg fun t _ =>
      ite_nonneg (mul_nonneg (hl s) (hl t)) le_rfl
  have hu : 0 ≤ ε * ∑ s, l s := mul_nonneg he.le (sum_nonneg (fun s _ => hl s))
  have hk : tailMass l (ε^2) ≤ (ε + ε⁻¹ * tailMass l (ε^2))^2 := by
    have ht : ε * (ε⁻¹ * tailMass l (ε^2)) = tailMass l (ε^2) :=
      mul_inv_cancel_left₀ he.ne' _
    nlinarith only [ht,hm,sq_nonneg ε,sq_nonneg (ε⁻¹ * tailMass l (ε^2))]
  rw [add_assoc]
  apply le_of_sq_le_sq _ (add_nonneg hu (by positivity))
  exact (overlap_sq_le (ε := ε) hn l hl a).trans
    ((add_le_add le_rfl hk).trans (by
      linarith only [mul_nonneg hu (show 0 ≤ ε + ε⁻¹ * tailMass l (ε^2) by positivity)]))

theorem gram (hn : 0 < n) (he : 0 < ε) (l : Spins n → ℝ≥0∞) (a : Spins n) :
    ∑ s, l s * ENNReal.ofReal (overlap s a) ≤
      ENNReal.ofReal ε * ∑ s, l s + ENNReal.ofReal ε +
      ENNReal.ofReal ε⁻¹ * tailMass l (ε^2) := by
  by_cases h : ∃ s, l s = ⊤
  · obtain ⟨s,hs⟩ := h
    have ht : ∑ s, l s = ⊤ := top_unique (hs ▸ single_le_sum
      (f := l) (fun _ _ => zero_le) (mem_univ s))
    rw [ht,ENNReal.mul_top (ENNReal.ofReal_pos.mpr he).ne',top_add,top_add]
    exact le_top
  push Not at h
  let r s := (l s).toReal
  have hr : ∀ s, 0 ≤ r s := fun _ => ENNReal.toReal_nonneg
  have ho : ∀ s, ENNReal.ofReal (r s) = l s := fun s => ENNReal.ofReal_toReal (h s)
  have hsum : ENNReal.ofReal (∑ s, r s) = ∑ s, l s := by
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => hr s]
    simp only [ho]
  have hn' : 0 ≤ ∑ s, r s := sum_nonneg fun s _ => hr s
  have ht : ENNReal.ofReal (tailMass r (ε^2)) = tailMass l (ε^2) := by
    have hpos (s t : Spins n) : 0 ≤ if ε^2 < overlap s t then r s * r t else 0 := by
      split
      · exact mul_nonneg (hr s) (hr t)
      · exact le_rfl
    unfold tailMass
    rw [ENNReal.ofReal_sum_of_nonneg fun s _ => sum_nonneg fun t _ => hpos s t]
    refine sum_congr rfl fun s _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun t _ => hpos s t]
    refine sum_congr rfl fun t _ => ?_
    split
    · rw [ENNReal.ofReal_mul (hr s),ho,ho]
    · exact ENNReal.ofReal_zero
  have hx : 0 ≤ tailMass r (ε^2) := by
    refine sum_nonneg fun s _ => sum_nonneg fun t _ => ?_
    split
    · exact mul_nonneg (hr s) (hr t)
    · exact le_rfl
  have hh := ENNReal.ofReal_le_ofReal (gram_real hn he r hr a)
  rw [ENNReal.ofReal_sum_of_nonneg fun s _ => mul_nonneg (hr s) (overlap_nonneg s a),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) he.le,
    ENNReal.ofReal_mul he.le,hsum,ENNReal.ofReal_mul (inv_nonneg.mpr he.le),ht] at hh
  simpa only [ENNReal.ofReal_mul (hr _),ho] using hh

end GraphClustering.Recovery
end
