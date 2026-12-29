module

public import DegreeExpectation
public import DegreeBias
public import DegreeMass
public import DegreeLaw

/-! Appendix N, Step 2 of Lean Lemma 17. The graph and labels have a joint
finite law. The signed expectation vanishes by global sign reversal.
For ordinary averages of a bounded function the total variation bound
controls the approximation error uniformly over the function. -/

@[expose] public section
noncomputable section

namespace GraphClustering.Degree

open Finset

variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {τ : ℝ}

def jointAvg (η : Param ℓ) (τ : ℝ) (H : (Fin n → Label ℓ) → Graph n → ℝ) : ℝ :=
  ∑ x, (∏ i, labelWeight η (x i)) * edgeAvg (edgeRate η τ x) (H x)

def degreeAverage (signed : Bool) (F : ℕ → ℝ) (x : Fin n → Label ℓ) (g : Graph n) : ℝ :=
  (∑ i, (if signed then (if (x i).2 then 1 else -1) else 1) * F (degree g i)) / n

/-- Simultaneously reversing all signs preserves the joint law and
negates the signed statistic. -/
theorem degreeAverage_signed_mean (η : Param ℓ) (τ : ℝ) (F : ℕ → ℝ) :
    jointAvg (n := n) η τ (degreeAverage true F) = 0 := by
  let flip : (Fin n → Label ℓ) → (Fin n → Label ℓ) := fun x i => ((x i).1, !(x i).2)
  have hinv : Function.Involutive flip := by
    intro x
    funext i
    simp [flip]
  have hrate (x : Fin n → Label ℓ) : edgeRate η τ (flip x) = edgeRate η τ x := by
    funext j
    simp [edgeRate, flip]
  have hsign (x : Fin n → Label ℓ) (g : Graph n) :
      degreeAverage true F (flip x) g = -degreeAverage true F x g := by
    unfold degreeAverage
    rw [← neg_div, ← sum_neg_distrib]
    congr 1
    refine sum_congr rfl ?_
    intro j _
    cases h : (x j).2 <;> simp [flip, h]
  let H (x : Fin n → Label ℓ) :=
    (∏ i, labelWeight η (x i)) * edgeAvg (edgeRate η τ x) (degreeAverage true F x)
  have hs : ∑ x, H x = ∑ x, -H x := by
    apply Fintype.sum_equiv (hinv.toPerm flip)
    intro x
    change H x = -H (flip x)
    simp only [H, hrate, edgeAvg, hsign, mul_neg, sum_neg_distrib, neg_neg]
    rfl
  rw [sum_neg_distrib] at hs
  change ∑ x, H x = 0
  linarith

private theorem freq_expansion (F : ℕ → ℝ) (x : Fin n → Label ℓ) (g : Graph n) :
    HasSum (fun k => freq k g * F k) (degreeAverage false F x g) := by
  have hs := (hasSum_sum (s := univ)
    (fun i _ => hasSum_ite_eq' (degree g i) (F (degree g i)))).div_const (n : ℝ)
  simp only [degreeAverage, Bool.false_eq_true, ite_false, one_mul]
  refine hs.congr_fun fun k => ?_
  rw [freq, div_mul_eq_mul_div, sum_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  split <;> simp_all

private theorem graph_expansion (η : Param ℓ) (τ : ℝ) (F : ℕ → ℝ) :
    HasSum (fun k => graphAvg (n := n) η τ (freq k) * F k)
      (jointAvg (n := n) η τ (degreeAverage false F)) := by
  unfold graphAvg jointAvg edgeAvg
  simp only [sum_mul, mul_assoc]
  exact hasSum_sum fun x _ => (hasSum_sum fun g _ =>
    (freq_expansion F x g).mul_left _).mul_left _

/-- The Poisson expectation of a bounded degree function is absolutely summable. -/
theorem degreeAverage_summable [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    {F : ℕ → ℝ} (hF : ∀ k, |F k| ≤ 1) :
    Summable (fun k => mass η k * F k) := by
  apply summable_abs_iff.mp
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_ (mass_hasSum hη).summable
  intro k
  have hm := (mass_pos hδ hη k).le
  rw [abs_mul, abs_of_nonneg hm]
  exact mul_le_of_le_one_right hm (hF k)

/-- A law-uniform error bound for every bounded degree function. -/
theorem degreeAverage_unsigned_mean [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (hn : 0 < n) (hR : R ≤ (n : ℝ)) {F : ℕ → ℝ} (hF : ∀ k, |F k| ≤ 1) :
    |jointAvg (n := n) η τ (degreeAverage false F) - ∑' k, mass η k * F k| ≤
      (∑' k, biasConst R k) / n := by
  let D (i : Fin ℓ) (k : ℕ) :=
    |((n-1).choose k : ℝ) * (η.2 i/n)^k * (1-η.2 i/n)^(n-1-k) - phi (η.2 i) k|
  have hd (i : Fin ℓ) : Summable (D i) ∧ (∑' k, D i k) ≤ (∑' k, biasConst R k) / n :=
    binomial_bias_l1 hn (hδ.le.trans (hη.rate i)) (hη.rate_le i) hR
  have hs := hasSum_sum (s := univ) fun i _ => (hd i).1.hasSum.mul_left (η.1 i)
  have hm := (graph_expansion (n := n) η τ F).sub (degreeAverage_summable hδ hη hF).hasSum
  have hh (k : ℕ) :
      |graphAvg (n := n) η τ (freq k) * F k - mass η k * F k| ≤ ∑ i, η.1 i * D i k := by
    rw [← sub_mul, abs_mul, graph_freq_mean hδ hη τ hn, mass, ← sum_sub_distrib]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hF k)).trans ?_
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply sum_le_sum
    intro i _
    rw [← mul_sub, abs_mul, abs_of_nonneg (hδ.le.trans (hη.weight i))]
  have hu : (∑ i, η.1 i * ∑' k, D i k) ≤ (∑' k, biasConst R k) / n := by
    refine (sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (hd i).2 (hδ.le.trans (hη.weight i))).trans_eq ?_
    rw [← sum_mul, hη.total, one_mul]
  rw [abs_le]
  exact ⟨neg_le.mp ((hasSum_le (fun k => (neg_le_abs _).trans (hh k)) hm.neg hs).trans hu),
    (hasSum_le (fun k => (le_abs_self _).trans (hh k)) hm hs).trans hu⟩

end GraphClustering.Degree
end
