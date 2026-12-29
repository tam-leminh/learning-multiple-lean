module

public import PathWalkLoadingRoots

/-! Exact means of the leading open and matched trace terms in (38). -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Finset MeasureTheory Degree PairTest
open scoped Classical

variable {ℓ n L : ℕ} {η : Param ℓ} {δ R τ : ℝ}
  {Q : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (Q i)]

private theorem signal_pair (x : Fin n → Label ℓ) (b : Fin n → ℝ) (i j : Fin n) :
    vertexSignal x b i * vertexSignal x b j =
      (vertexSign (x i).2 * vertexSign (x j).2 / n) *
        (Real.sqrt (b i) * Real.sqrt (b j)) := by
  change vertexSign (x i).2 * Real.sqrt (b i / n) *
    (vertexSign (x j).2 * Real.sqrt (b j / n)) = _
  simp only [Real.sqrt_div' _ (Nat.cast_nonneg n)]
  rw [mul_mul_mul_comm, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  ring

private theorem integrable_roots (hQ : ∀ i, ∀ᵐ t ∂Q i, t ∈ Set.Icc (0:ℝ) 2)
    (x : Fin n → Label ℓ) (i j : Fin n) :
    Integrable (fun b => Real.sqrt (b i) * Real.sqrt (b j)) (loadingLaw Q x) := by
  have hx (k : Fin n) : ∀ᵐ b ∂loadingLaw Q x, b k ∈ Set.Icc (0:ℝ) 2 :=
    (Measure.tendsto_eval_ae_ae (μ := fun k => Q (x k).1) (i := k)).eventually (hQ _)
  refine Integrable.of_bound (by fun_prop) (Real.sqrt 2 * Real.sqrt 2) ?_
  filter_upwards [hx i, hx j] with b hi hj
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (Real.sqrt_le_sqrt hi.2) (Real.sqrt_le_sqrt hj.2)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem leadingOpen_measurable (η : Param ℓ) (e : Candidate) (L : ℕ) :
    Measurable (leadingOpen (n := n) η e L) := by
  apply measurable_from_prod_countable_right
  rintro ⟨x,g,h⟩
  simp only [leadingOpen, observedPiece, signal_pair]
  fun_prop

private theorem openPiece_integrable (hQ : ∀ i, ∀ᵐ t ∂Q i, t ∈ Set.Icc (0:ℝ) 2)
    (η : Param ℓ) (e : Candidate) (s : Seg n L)
    (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    Integrable (fun b => observedPiece η e ((x,g,h),b) s *
      (vertexSignal x b (start s) * vertexSignal x b (stop s))) (loadingLaw Q x) := by
  simp only [signal_pair, observedPiece]
  exact ((integrable_roots hQ x _ _).const_mul _).const_mul _

theorem leadingOpen_integrable (hQ : ∀ i, ∀ᵐ t ∂Q i, t ∈ Set.Icc (0:ℝ) 2)
    (e : Candidate) (L : ℕ) :
    Integrable (leadingOpen η e L) (Basis.comparison n η τ Q) := by
  apply comparison_integrable (leadingOpen_measurable _ _ _)
  intro x g h
  exact integrable_finsetSum _ (fun s _ => openPiece_integrable hQ η e s x g h)

theorem leadingTrace_measurable (η : Param ℓ) (e f : Candidate) (L : ℕ) :
    Measurable (leadingTrace (n := n) η e f L) := by
  apply measurable_from_prod_countable_right
  rintro ⟨x,g,h⟩
  exact measurable_const (a := leadingTrace η e f L ((x,g,h),0))

theorem leadingTrace_integrable (e f : Candidate) (L : ℕ) :
    Integrable (leadingTrace η e f L) (Basis.comparison n η τ Q) := by
  apply comparison_integrable (leadingTrace_measurable _ _ _ _)
  intro x g h
  exact integrable_const (leadingTrace η e f L ((x,g,h),0))

variable [NeZero ℓ]

/-- After conditioning on the auxiliary generating types and the graph,
the matched trace is deterministic. -/
theorem posterior_leadingTrace (hδ : 0 < δ) (hη : InBox δ R η)
    (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (e f : Candidate) (L : ℕ) (x : Fin n → Label ℓ) (g : Graph n) :
    posteriorMean η Q (leadingTrace η e f L) x g = Tree.treeObservable η e f L true x g := by
  have hswap (h : Fin n → Fin ℓ) :
      swapLabels (swapLabels x h) (fun i => (x i).1) = x := rfl
  rw [Tree.treeObservable_trace]
  simp only [posteriorMean, leadingTrace, observedPiece, hswap, integral_const,
    probReal_univ, one_smul, ← sum_mul,
    product_total (w := fun i => posterior η (Degree.degree g i)) (fun i => posterior_sum hδ hη _),
    one_mul]

/-- Open paths retain the signs of the generative labels. Integrating the
loadings under the posterior law contributes the other candidate. -/
theorem posterior_leadingOpen (hδ : 0 < δ) (hη : InBox δ R η)
    (hQ : ∀ i, ∀ᵐ t ∂Q i, t ∈ Set.Icc (0:ℝ) 2) (τ : ℝ)
    (e : Candidate) (L : ℕ) (x : Fin n → Label ℓ) (g : Graph n) :
    posteriorMean η Q (leadingOpen η e L) x g =
      Tree.treeObservable η e (fromTriple η (Basis.loadingTriple Q τ)) L false x g := by
  have hswap (h : Fin n → Fin ℓ) :
      swapLabels (swapLabels x h) (fun i => (x i).1) = x := rfl
  have hsign (h : Fin n → Fin ℓ) (i : Fin n) : (swapLabels x h i).2 = (x i).2 := rfl
  rw [Tree.treeObservable_open, sum_div, posteriorMean]
  simp only [leadingOpen, integral_finsetSum _ (fun s _ => openPiece_integrable hQ η e s _ _ _),
    mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← posterior_roots hδ hη hQ τ x g s]
  simp only [signal_pair, observedPiece, hswap, hsign, integral_const_mul,
    sum_mul, mul_sum, sum_div]
  refine sum_congr rfl fun h _ => ?_
  ring

theorem leadingTrace_integral (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (e f : Candidate) (L : ℕ) :
    (∫ v, leadingTrace η e f L v ∂Basis.comparison n η τ Q) =
      jointAvg (n := n) η τ (Tree.treeObservable η e f L true) := by
  rw [integral_comparison hδ hη ht hn (leadingTrace_measurable _ _ _ _)
    (leadingTrace_integrable _ _ _)]
  exact congrArg (jointAvg (n := n) η τ) (funext fun x => funext fun g =>
    posterior_leadingTrace hδ hη Q e f L x g)

theorem leadingOpen_integral (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n)
    (hQ : ∀ i, ∀ᵐ t ∂Q i, t ∈ Set.Icc (0:ℝ) 2)
    (e : Candidate) (L : ℕ) :
    (∫ v, leadingOpen η e L v ∂Basis.comparison n η τ Q) =
      jointAvg (n := n) η τ (Tree.treeObservable η e (fromTriple η (Basis.loadingTriple Q τ)) L false) := by
  rw [integral_comparison hδ hη ht hn (leadingOpen_measurable _ _ _)
    (leadingOpen_integrable hQ _ _)]
  exact congrArg (jointAvg (n := n) η τ) (funext fun x => funext fun g =>
    posterior_leadingOpen hδ hη hQ τ e L x g)

end GraphClustering.Path.Walk
end
