module

public import IntervalCover

/-! Separate the outer range, open-closed dyadic shells and the closed last ball. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Interval

variable {Θ Ω ι : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {ε : ℝ} {B : IntervalPartition ι ε}
variable {m n J d j : ℕ} {T V u H R Δ : ℝ} {κ : ℕ → ℝ} {a : ℝ≥0∞}


def price (m n J : ℕ) (T H R u : ℝ) (κ : ℕ → ℝ) (j : ℕ) :=
  if j = J then R * fineFactor m n J T (κ J) u else H * shellFactor m j (κ j)

theorem price_pos (hT : 0 ≤ T) (hH : 0 < H) (hR : 0 < R) (m n J : ℕ) (u : ℝ)
    (κ : ℕ → ℝ) (j : ℕ) : 0 < price m n J T H R u κ j := by
  unfold price
  split
  · exact mul_pos hR (fine_pos _ _ _ hT _ _)
  · exact mul_pos hH (exp_pos _)

theorem shell_zero (m : ℕ) (h : κ 0 = 0) : shellFactor m 0 (κ 0) = 1 := by
  simp [shellFactor,cycleTime,h]

theorem locate (h : Δ ≤ spacing 1) (hl : spacing J < Δ) :
    ∃ j, 1 ≤ j ∧ j < J ∧ spacing (j+1) < Δ ∧ Δ ≤ spacing j := by
  induction J with
  | zero => exact False.elim ((not_lt.mpr (h.trans (spacing_anti (Nat.zero_le 1)))) hl)
  | succ k ih =>
    by_cases hk : spacing k < Δ
    · obtain ⟨j,hj,hjk,hs,hs'⟩ := ih hk
      exact ⟨j,hj,hjk.trans (Nat.lt_succ_self _),hs,hs'⟩
    have : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; exact (not_lt.mpr h) hl)
    exact ⟨k,this,Nat.lt_succ_self _,hl,le_of_not_gt hk⟩

theorem priced (h : Estimates a m n J Δ T κ H R u) (hκ : κ 0 = 0) (hJ : 1 ≤ J) :
    ∃ j ∈ range (J+1), (j = 0 ∨ Δ ≤ spacing j) ∧
      a ≤ ENNReal.ofReal (price m n J T H R u κ j) := by
  by_cases hd : Δ ≤ spacing J
  · exact ⟨J,by simp,Or.inr hd,by simpa [price] using h.fine hd⟩
  by_cases h1 : Δ ≤ spacing 1
  · obtain ⟨j,hj,hj',hs,hs'⟩ := locate h1 (lt_of_not_ge hd)
    exact ⟨j,mem_range.mpr (by omega),Or.inr hs',
      by simpa only [price,ite_eq_right hj'.ne] using h.shell j hj hj' hs hs'⟩
  rw [spacing_one] at h1
  exact ⟨0,by simp,Or.inl rfl,by
    simpa only [price,ite_eq_right (show 0 ≠ J by omega),shell_zero m hκ,mul_one]
      using h.apart (lt_of_not_ge h1)⟩

def s (j : ℕ) := j * log 2

def term (m d j : ℕ) (k ε : ℝ) :=
  exp ((m/2 - (d:ℝ))*s j + k) * min 1 (ε * exp (s j))

def lastTerm (m d J : ℕ) (T k u : ℝ) :=
  (1+T)^m * exp (m*T - cycleTime m J/2 - d*s J + k) * exp u

def bound (m d n J : ℕ) (T ε u : ℝ) (κ : ℕ → ℝ) :=
  (∑ j ∈ range J, term m d j (κ j) ε) + lastTerm m d J T (κ J) u + ((n:ℝ)^2)⁻¹

theorem s_nonneg (j : ℕ) : 0 ≤ s j :=
  mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))

theorem term_pos (m d j : ℕ) (k : ℝ) (he : 0 < ε) : 0 < term m d j k ε := by
  unfold term
  positivity

theorem last_pos (m d J : ℕ) (hT : 0 ≤ T) (k u : ℝ) : 0 < lastTerm m d J T k u := by
  unfold lastTerm
  positivity

theorem exp_s (j : ℕ) : exp (s j) = (2:ℝ)^j := by
  rw [s,exp_natCast_mul,exp_log (by norm_num : (0:ℝ) < 2)]

theorem spacing_exp (j : ℕ) : spacing j = exp (-s j) := by
  rw [exp_neg,exp_s,spacing]

theorem amount_eq (V ε : ℝ) (d j : ℕ) :
    amount V d ε j = V * exp (-(d:ℝ)*s j) * min 1 (ε * exp (s j)) := by
  rw [amount,spacing_exp,← exp_natCast_mul,neg_mul,mul_neg,div_eq_mul_inv,exp_neg (s j),inv_inv]

theorem shell_charge (hj : j < J) (he : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (m n d : ℕ) (T R u : ℝ) (κ : ℕ → ℝ) :
    price m n J T H R u κ j * amount V d ε j ≤ H*V * term m d j (κ j) ε := by
  rw [price,ite_eq_right hj.ne,shellFactor,amount_eq,term]
  have ht : cycleTime m j ≤ m * s j := (cycleTime_bounds m j).2
  calc
    _ = H*V * (exp (cycleTime m j/2 + κ j + -(d:ℝ) * s j) * min 1 (ε*exp (s j))) := by
      rw [exp_add (cycleTime m j/2 + κ j)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact exp_le_exp.mpr (by linarith)

theorem last_charge (hR : 0 < R) (hV : 0 < V) (hT : 0 ≤ T)
    (m n d J : ℕ) (H u : ℝ) (κ : ℕ → ℝ) :
    price m n J T H R u κ J * amount V d ε J ≤
      R*V * (lastTerm m d J T (κ J) u + ((n:ℝ)^2)⁻¹) := by
  have hv : exp (-(d:ℝ)*s J) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by simp) (s_nonneg J))
  have : 0 < fineFactor m n J T (κ J) u := fine_pos _ _ _ hT _ _
  rw [price,ite_eq_left rfl,amount_eq]
  calc
    _ ≤ R * fineFactor m n J T (κ J) u * (V * exp (-(d:ℝ)*s J)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (min_le_left _ _)) (by positivity)
    _ = R*V * (lastTerm m d J T (κ J) u + ((n:ℝ)^2)⁻¹ * exp (-(d:ℝ)*s J)) := by
      rw [fineFactor,core,lastTerm,
        show m*T - cycleTime m J/2 + κ J + u =
          (m*T - cycleTime m J/2 - d*s J + κ J) + u + d*s J by ring,
        exp_add _ ((d:ℝ)*s J),exp_add _ u,neg_mul,exp_neg]
      field_simp
    _ ≤ _ := by gcongr; exact mul_le_of_le_one_right (by positivity) hv

theorem charge (he : 0 < ε) (hH : 0 < H) (hR : 0 < R) (hV : 0 < V) (hT : 0 ≤ T)
    (m n d J : ℕ) (u : ℝ) (κ : ℕ → ℝ) :
    (∑ j ∈ range (J+1), price m n J T H R u κ j * amount V d ε j) ≤
    max H R * V * bound m d n J T ε u κ := by
  rw [sum_range_succ,bound,add_assoc (∑ _ ∈ _, _),mul_add (max H R * V),mul_sum]
  refine add_le_add (sum_le_sum ?_) ((last_charge hR hV hT m n d J H u κ).trans ?_)
  · intro j hj
    exact (shell_charge (mem_range.mp hj) he hH hV m n d T R u κ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hV.le)
        (term_pos _ _ _ _ he).le)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hV.le)
      (add_nonneg (last_pos _ _ _ hT _ _).le (by positivity))

end GraphClustering.Interval
end
