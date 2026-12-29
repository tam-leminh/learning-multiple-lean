module

public import CycleMultiGram
public import CycleTail

/-! Appendix P, Steps 3–4. After grouping a finite expansion by its
remaining traces, every complete pair contributes exactly the comparison
quadratic form. The finite regrouping and local estimates remain inputs. -/

@[expose] public section
open Finset MeasureTheory
namespace GraphClustering.Cycle.Multi
noncomputable section

def paired (q : ℝ) (j : ℕ) : ℝ :=
  q ^ j * Nat.doubleFactorial (2*j-1)

def removed (q : ℝ) (h b : ℕ) : ℝ :=
  if Even (h-b) then paired q ((h-b)/2) else 0

private theorem odd_df_mono : Monotone (fun j : ℕ => Nat.doubleFactorial (2*j-1)) := by
  apply monotone_nat_of_le_succ
  intro j
  change Nat.doubleFactorial (2*j-1) ≤ Nat.doubleFactorial (2*j.succ-1)
  rw [show 2*j.succ-1 = 2*j+1 by omega, Nat.doubleFactorial_add_one]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem paired_bound {q v : ℝ} (hq : 0 ≤ q) (hv : max 1 q ≤ v) {k j : ℕ} (hk : k ≤ j) :
    paired q k ≤ paired v j := by
  obtain ⟨hv, hqv⟩ := max_le_iff.mp hv
  unfold paired
  exact mul_le_mul ((pow_le_pow_left₀ hq hqv _).trans (pow_le_pow_right₀ hv hk))
    (Nat.cast_le.mpr (odd_df_mono hk)) (by positivity) (by positivity)

variable {ρ : Type*} {M n h b₀ : ℕ} {K J L : ℝ}

def groupedResidual (D : ResidualTerms ρ) (M h : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ P ∈ range (2*h*M+1), ∑ t ∈ range (2*P+1) ×ˢ range (2*P+1) ×ˢ range (2*P+1),
    ∑ d ∈ D.entries P t, w t.1 * D.value d

def rate (K J : ℝ) (h : ℕ) (a : ℝ) := 27 * (countConstant (4*K*J) * (h : ℝ)^5 * a)

theorem grouped_bound {D : ResidualTerms ρ} (hd : ResidualBounds D n M h b₀ K J L)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (ha : cycleError M n L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (hh : 1 ≤ h) (hb : 1 ≤ b₀) (hs : rate K J h (cycleError M n L) ≤ 1/2)
    {C : ℝ} (hC : 0 ≤ C) {w : ℕ → ℝ} (hw : ∀ b, |w b| ≤ C) :
    |groupedResidual D M h w| ≤
      C * (2 * (rate K J h (cycleError M n L))^((b₀+1)/2)) := by
  obtain ⟨hsum, hbound⟩ := residual_sum_bound hd hn hL ha hK hJ hh hb hs
  have hnonneg (P : ℕ) : 0 ≤ residualLevel D P :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((hsum.sum_le_tsum (range (2*h*M+1)) (fun P _ => hnonneg P)).trans hbound) hC)
  simp only [groupedResidual, residualLevel, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun P _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hw _) (abs_nonneg _)

variable {I R ι κ : Type*} [Fintype I] [Fintype R] [DecidableEq R]
  [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def wickSum (h M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ) (mix : Bool) :=
  ∑ t : Fin h → JointChoice (ι × κ) M (fun _ : I => mix), contract
    (fun j => jointAtom M A s b (fun _ => mix) (t j))

/-- Purely finite hypothesis. The first term removes every trace, and the
remaining terms record the number b of traces outside complete pairs. -/
def Regroup (j M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (D : ResidualTerms ρ) : Prop :=
  wickSum (2*j) M A s b false = paired (comparisonVar M A s b) j +
    groupedResidual D M (2*j) (removed (comparisonVar M A s b) (2*j))

/-- For differences, every trace uses both a shift and a noise position.
There are no complete pairs to remove. -/
def RegroupMixed (j M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (D : ResidualTerms ρ) : Prop :=
  wickSum (2*j) M A s b true = groupedResidual D M (2*j) (fun _ => 1)

def jointScore (M : ℕ) (A : I → Coordinate ι κ) (s : I → R) (b : I → ℝ)
    (mix : Bool) (z : R → ι × κ → ℝ) :=
  ∑ i, b i * centeredScore M (A i) mix (z (s i))

variable [Nonempty ι] [Nonempty κ]

theorem integrable_power (h M : ℕ) (A : I → Coordinate ι κ) (s : I → R)
    (b : I → ℝ) (mix : Bool) :
    Integrable (fun z => jointScore M A s b mix z ^ h)
      (Measure.pi (fun _ : R => noise (ι × κ))) := by
  let T := JointChoice (ι × κ) M (fun _ : I => mix)
  let a := jointAtom M A s b (fun _ => mix)
  have he (z) : jointScore M A s b mix z ^ h =
      ∑ t : Fin h → T, ∏ i, (a (t i)).eval z := by
    have hv : jointScore M A s b mix z = ∑ t, (a t).eval z := by
      rw [Fintype.sum_sigma]
      exact sum_congr rfl fun i _ => scoreAtom_sum M (A i) mix (s i) (b i) z
    rw [hv]
    simpa only [prod_const, card_univ, Fintype.card_fin] using
      Fintype.prod_sum (κ := fun _ : Fin h => T) (fun _ t => (a t).eval z)
  simp only [he]
  exact integrable_finsetSum _ fun t _ => integrable_atoms (fun i => a (t i))

end
end GraphClustering.Cycle.Multi
