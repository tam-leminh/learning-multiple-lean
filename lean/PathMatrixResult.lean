module

public import PathMatrixSwap
public import PathMatrixGraph
public import PairVertex

/-! Appendix N, (38). Assembly of the graph, auxiliary type draws,
conditional loading laws, fitted degree parameter and simultaneous
normalization. The fixed-parameter raw estimates are hypotheses. -/

@[expose] public section
open MeasureTheory Filter Real
open scoped Classical
namespace GraphClustering.Path
open Degree
noncomputable section

variable {ℓ n : ℕ} {ι : Type*} {δ R : ℝ}

/-- A total version of the raw profile in (35). The zero extension is
excluded by the positive norm requirements in the result below. -/
def vector (θ : Param ℓ) (e : Candidate) : Space :=
  if h : Summable (fun i => coordinate θ e i ^ 2) then lift _ h else 0

theorem vector_apply (θ : Param ℓ) (e : Candidate) (h : 0 < ‖vector θ e‖)
    (i : Degree.Coord) : vector θ e i = coordinate θ e i := by
  unfold vector at h ⊢
  split
  · rfl
  · rename_i hn
    simp [hn] at h

theorem vector_triple [NeZero ℓ] {θ : Param ℓ} {e : Triple ℓ} {τ B : ℝ}
    (hδ : 0 < δ) (hθ : InBox δ R θ) (hB : B < 1) (he : Admissible θ τ B e) :
    vector θ (fromTriple θ e) = lift (Degree.raw θ e) (summable_admissible hδ hθ hB he) := by
  unfold vector
  simp only [coordinate_eq, dite_eq_left (summable_admissible hδ hθ hB he)]

def vertexSignal (x : Fin n → Label ℓ) (b : Vec n) : Vec n :=
  signal (fun v => if (x v).2 then 1 else -1) b

def graphMatrices (θ : Param ℓ) (g : Graph n) (h : Fin n → Fin ℓ)
    (L : ℕ) (e : ι → Candidate) (i : ι) : Mat n :=
  raw (fromGraph θ g h) L (e i)

/-- Conditional outer probability of failure given the labels, graph and
auxiliary draws. A single event covers the full candidate family. -/
def failure (Q : Fin ℓ → Measure ℝ) (P : PairTest.Vertex n ℓ → Prop) : JointTest ℓ n :=
  fun x g h => (PairTest.loadingLaw Q x).real {b | ¬ P ((x,g,h),b)}

theorem failure_bounds (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
    (P : PairTest.Vertex n ℓ → Prop) (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ) :
    failure Q P x g h ∈ Set.Icc (0 : ℝ) 1 := by
  have : IsProbabilityMeasure (PairTest.loadingLaw Q x) := by
    unfold PairTest.loadingLaw
    infer_instance
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

def rawEvent (θ : Param ℓ) (L : ℕ) (s : Candidate) (e : ι → Candidate)
    (M c : ℝ) (y : PairTest.Vertex n ℓ) : Prop :=
  RawBounds (graphMatrices θ y.1.2.1 y.1.2.2 L e) (vertexSignal y.1.1 y.2)
    (vector θ s) (fun i => vector θ (e i)) M (c * scale n)

def mixedEvent (η θ : Param ℓ) (L : ℕ) (s : Candidate) (e : ι → Candidate)
    (ν lam M d c : ℝ) (y : PairTest.Vertex n ℓ) : Prop :=
  MixedBounds (graphMatrices θ y.1.2.1 y.1.2.2 L e) (vertexSignal y.1.1 y.2)
    (vector η s) (fun i => vector θ (e i)) ν lam M d (c * scale n)

/-- From the fixed-parameter raw estimates in (46) and the bounds on the
second and fourth moments to (38) at the same-graph fit. The candidate index
type can be infinite. Both families of degree functions can depend on n.
Only the generating profile is transported back to the true degree law. -/
theorem fitted_paths_uniform [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (t m : ℝ), t < 1 → 0 < m → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ (K d c : ℝ), 0 ≤ K → 0 < d → 0 < c →
      ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ t → ∀ (η : Param ℓ), η ∈ S →
      ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
        (s : Param ℓ → Candidate) (e : Param ℓ → ι → Candidate) (L : ℕ) (ν lam M b : ℝ),
      0 ≤ b → 0 < ‖vector η (s η)‖ → ‖vector η (s η)‖ ≤ M →
      0 ≤ ν → ν ≤ M → ν * ‖vector η (s η)‖ = √lam →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        (∀ i, 2 * d ≤ ‖vector θ (e θ i)‖) ∧
        0 < ‖vector θ (s θ)‖ ∧
        ‖vector θ (s θ) - vector η (s η)‖ ≤ K * paramDistance θ η ∧
        Expect (jointMass θ τ) (failure (n := n) Q (rawEvent θ L (s θ) (e θ) M c)) ≤
          b * (n : ℝ) ^ (-H)) →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      Expect (fittedMass η τ θ) (fun x g h =>
        failure Q (mixedEvent η (θ g) L (s η) (e (θ g)) ν lam M d c) x g h) ≤
        (C + A * √b) * (n : ℝ) ^ (-m) := by
  obtain ⟨A, fit, hA, hmeas, hfit⟩ := fitted_joint_failure_uniform hδ hR hbox hsub
  refine ⟨A, fit, hA, hmeas, fun t m ht hm => ?_⟩
  obtain ⟨C,H,hC,hH,hbound⟩ := hfit t m ht hm
  refine ⟨C,H,hC,hH,fun K d c hK hd hc => ?_⟩
  filter_upwards [hbound, fit_eventually hd hc (K * C),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2 * R ^ 2 / δ))]
    with n hn hs hn'
  intro τ hτ η hη Q hQ s e L ν lam M b hb hS hM hν hνM hlam hfixed
  apply hn τ hτ η hη (fun θ => failure Q (mixedEvent η θ L (s η) (e θ) ν lam M d c)) b hb
  · exact fun _ _ => failure_bounds Q _
  · intro θ hθ hnear
    obtain ⟨hlower, _, hdist, hraw⟩ := hfixed θ hθ hnear
    have hdiff := hdist.trans (mul_le_mul_of_nonneg_left hnear hK)
    rw [← mul_assoc] at hdiff
    refine le_trans ?_ hraw
    apply Expect_mono (jointMass_nonneg hδ (hsub _ hθ) (hτ.trans ht.le) hn')
    intro x g j
    have : IsProbabilityMeasure (PairTest.loadingLaw Q x) := by
      unfold PairTest.loadingLaw
      infer_instance
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro a hbad hgood
    apply hbad
    exact raw_to_mixed hd (mul_nonneg hc.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      hs.2 hlower hS hM hν hνM hlam (hdiff.trans hs.1) hgood

/-- Specialization to a fixed interaction. -/
theorem fitted_paths [NeZero ℓ] {S : Set (Param ℓ)} (hδ : 0 < δ) (hR : δ ≤ R)
    (hbox : S.Nonempty) (hsub : ∀ θ ∈ S, InBox δ R θ) :
    ∃ (A : ℕ) (fit : ℕ → (Fin (2 * ℓ) → ℝ) → Param ℓ), 0 < A ∧
      (∀ n : ℕ, 0 < n → Measurable (fit n)) ∧
      ∀ (τ m : ℝ), |τ| < 1 → 0 < m → ∃ C H : ℝ, 0 < C ∧ 0 < H ∧
      ∀ (K d c : ℝ), 0 ≤ K → 0 < d → 0 < c →
      ∀ᶠ n : ℕ in atTop, ∀ (η : Param ℓ), η ∈ S →
      ∀ (Q : Fin ℓ → Measure ℝ) [∀ i, IsProbabilityMeasure (Q i)]
        (s : Param ℓ → Candidate) (e : Param ℓ → ι → Candidate) (L : ℕ) (ν lam M b : ℝ),
      0 ≤ b → 0 < ‖vector η (s η)‖ → ‖vector η (s η)‖ ≤ M →
      0 ≤ ν → ν ≤ M → ν * ‖vector η (s η)‖ = √lam →
      (∀ θ ∈ S, paramDistance θ η ≤ C * √(log n / n) →
        (∀ i, 2 * d ≤ ‖vector θ (e θ i)‖) ∧
        0 < ‖vector θ (s θ)‖ ∧
        ‖vector θ (s θ) - vector η (s η)‖ ≤ K * paramDistance θ η ∧
        Expect (jointMass θ τ) (failure (n := n) Q (rawEvent θ L (s θ) (e θ) M c)) ≤
          b * (n : ℝ) ^ (-H)) →
      let θ := fun g : Graph n => fit n (histogram ℓ g)
      Expect (fittedMass η τ θ) (fun x g h =>
        failure Q (mixedEvent η (θ g) L (s η) (e (θ g)) ν lam M d c) x g h) ≤
        (C + A * √b) * (n : ℝ) ^ (-m) := by
  obtain ⟨A,fit,hA,hmeas,hfit⟩ := fitted_paths_uniform (ι := ι) hδ hR hbox hsub
  refine ⟨A,fit,hA,hmeas,fun τ m ht hm => ?_⟩
  obtain ⟨C,H,hC,hH,hh⟩ := hfit |τ| m ht hm
  refine ⟨C,H,hC,hH,fun K d c hK hd hc => ?_⟩
  filter_upwards [hh K d c hK hd hc] with n h
  exact h τ le_rfl

end
end GraphClustering.Path

