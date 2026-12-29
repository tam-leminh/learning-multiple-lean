module

public import ShortGaussianOrder

/-! Slice a high score into intervals of unit length. Lemma 16(i) bounds the
probability on each slice by the product of a normal tail and a path probability. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortGaussian

variable {Ω I J : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
variable {μ : Measure Ω} {Z : Ω → J → ℝ} {D : Ω → ℝ} {G : Ω → I → ℝ}
variable {t p : I → ℝ} {w : J → I} {c : J → ℝ} {B b : ℝ}

def low (G : Ω → I → ℝ) (w : J → I) (c : J → ℝ) (y : ℝ) :=
  {ω | ∀ j, G ω (w j) ≤ y + c j}

def bad (G : Ω → I → ℝ) (w : J → I) (c : J → ℝ) (t p : I → ℝ) (b : ℝ) :=
  {ω | ∃ i, ∀ j, G ω (w j) ≤ (G ω i - t i - p i + 2 + b) + c j}

def slice (G : Ω → I → ℝ) (w : J → I) (c : J → ℝ) (t p : I → ℝ) (b : ℝ)
    (i : I) (k : ℕ) :=
  {ω | t i + p i - 2 + k ≤ G ω i ∧ ∀ j, G ω (w j) ≤ b + k + 1 + c j}

theorem bad_measurable (h : Measurable G) (w : J → I) (c : J → ℝ) (t p : I → ℝ) (b : ℝ) :
    MeasurableSet (bad G w c t p b) := by
  simp only [bad,Set.ofPred_exists,Set.ofPred_forall]
  exact MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (by fun_prop) (by fun_prop)

omit [Fintype I] [Fintype J] [MeasurableSpace Ω] in
theorem bad_cases (G : Ω → I → ℝ) (w : J → I) (c : J → ℝ) (t p : I → ℝ) (b : ℝ) :
    bad G w c t p b ⊆ low G w c b ∪ ⋃ i, ⋃ k, slice G w c t p b i k := by
  rintro ω ⟨i,hi⟩
  by_cases h : G ω i - t i - p i + 2 ≤ 0
  · exact .inl fun j => (hi j).trans (by linarith)
  let k := ⌊G ω i - t i - p i + 2⌋₊
  have hk : (k:ℝ) ≤ G ω i - t i - p i + 2 := Nat.floor_le (le_of_not_ge h)
  have hk' : G ω i - t i - p i + 2 < (k:ℝ) + 1 := Nat.lt_floor_add_one _
  refine .inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,?_,?_⟩⟩)
  · linarith
  intro j
  exact (hi j).trans (by linarith)

theorem union_bound [IsFiniteMeasure μ] {f : ℕ → ℝ} (hf : Summable f)
    (E : ℕ → Set Ω) (h : ∀ k, μ.real (E k) ≤ f k) :
    μ.real (⋃ k, E k) ≤ ∑' k, f k := by
  have hp (k) : 0 ≤ f k := measureReal_nonneg.trans (h k)
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp
  rw [ofReal_measureReal, ENNReal.ofReal_tsum_of_nonneg hp hf]
  refine (measure_iUnion_le _).trans (tsum_le_tsum fun k => ?_)
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (h _)

def weight (k : ℕ) := 2 * exp (2 - k / 2)

theorem weight_nonneg (k : ℕ) : 0 ≤ weight k := by unfold weight; positivity

theorem weight_summable : Summable weight := by
  have h := summable_geometric_of_lt_one (exp_pos (-1/2)).le (exp_lt_one_iff.mpr (by norm_num))
  apply (h.mul_left (2 * exp 2)).congr
  intro k
  rw [weight, ← exp_natCast_mul, mul_assoc, ← exp_add]
  ring_nf

theorem arithmetic {T P : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b) (k : ℕ) :
    exp (T/2 - (T+P-2+k)) * (B * (1+(b+k+1))) ≤
      B * (1+b) * exp (-T/2-P) * weight k := by
  have ha : 1+(b+k+1) ≤ (1+b) * (2 * exp (k/2)) := by
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp ((k:ℝ)/2))
      (show 0 ≤ 1+b by positivity)
    nlinarith [mul_nonneg hb (Nat.cast_nonneg (α := ℝ) k)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hB) (exp_pos _).le).trans_eq ?_
  calc
    _ = B * (1+b) * 2 * (exp (T/2 - (T+P-2+k)) * exp (k/2)) := by ring
    _ = _ := by
      rw [weight, ← exp_add, show T/2 - (T+P-2+k) + k/2 = -T/2-P+(2-k/2) by ring, exp_add]
      ring

theorem slice_bound (h : HasGaussianLaw G μ) (hm : ∀ i, (∫ ω, G ω i ∂μ) = 0)
    (ht : ∀ i, cov[fun ω => G ω i, fun ω => G ω i; μ] = t i)
    (hc : ∀ i j, 0 ≤ cov[fun ω => G ω i, fun ω => G ω (w j); μ])
    (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hlow : ∀ y : ℝ, 0 ≤ y → μ.real (low G w c y) ≤ B * (1+y)) (i : I) (k : ℕ) :
    μ.real (slice G w c t p b i k) ≤ B * (1+b) * exp (-t i/2-p i) * weight k := by
  have htail := tail (GaussianOrder.coordinate_law h i) (hm i) (t i + p i - 2 + k)
  rw [ht] at htail
  refine (anti h hm i w (hc i) (t i + p i - 2 + k) (fun j => b+k+1+c j)).trans ?_
  exact (mul_le_mul htail (hlow (b+k+1) (by positivity)) measureReal_nonneg
    (exp_pos _).le).trans (arithmetic hB hb k)

theorem bad_bound (h : HasGaussianLaw G μ) (hm : ∀ i, (∫ ω, G ω i ∂μ) = 0)
    (ht : ∀ i, cov[fun ω => G ω i, fun ω => G ω i; μ] = t i)
    (hc : ∀ i j, 0 ≤ cov[fun ω => G ω i, fun ω => G ω (w j); μ])
    (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hlow : ∀ y : ℝ, 0 ≤ y → μ.real (low G w c y) ≤ B * (1+y)) :
    μ.real (bad G w c t p b) ≤
      B * (1+b) * (1 + (∑ i, exp (-t i/2 - p i)) * ∑' k, weight k) := by
  have := h.isProbabilityMeasure
  refine (measureReal_mono (bad_cases _ _ _ _ _ _)).trans
    ((measureReal_union_le _ _).trans ?_)
  rw [mul_add, mul_one]
  refine add_le_add (hlow b hb) ((measureReal_iUnion_fintype_le _).trans ?_)
  rw [← mul_assoc, mul_sum, sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [← weight_summable.tsum_mul_left]
  exact union_bound (weight_summable.mul_left _) _ (slice_bound h hm ht hc hB hb hlow i)

end GraphClustering.ShortGaussian
end
