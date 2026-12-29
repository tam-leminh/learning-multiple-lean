module

public import PairNetwork
public import CycleMeanResidual
public import PathMatrixResult

/-! Appendix E. Specializing the two estimates from Appendices N and P.
For the fixed pair, one candidate and two trace factors suffice. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology
open GraphClustering.Degree GraphClustering.Cycle
open scoped RealInnerProductSpace

namespace GraphClustering.PairTest

variable {ℓ n p : ℕ} {η : Param ℓ} {e f : Triple ℓ}
    {δ R τ B ν K J : ℝ}

theorem mixed_path_bounds [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (hB : B < 1) (he : Admissible η τ B e) (hf : Admissible η τ B f)
    {L : ℕ} {G : Set (Vertex n ℓ)} {M d a : ℝ}
    (hm : ∀ v ∈ G, Path.mixedEvent η η L (Path.fromTriple η f)
      (fun _ : Unit => Path.fromTriple η e) ν 1 M d a v) :
    PathBounds η e L ν (∑' i, profile η f i * profile η e i) (Path.signalFactor M d * a) G := by
  intro v hv
  refine ⟨(hm v hv).positive (), ?_⟩
  have h := (hm v hv).openForm ()
  rw [Real.sqrt_one, one_mul, Path.vector_triple hδ hη hB hf,
    Path.vector_triple hδ hη hB he, lp.inner_eq_tsum] at h
  have hi := Path.summable_admissible hδ hη hB hf
  have hj := Path.summable_admissible hδ hη hB he
  have heq : (∑' i, ⟪Path.profile (Path.lift _ hi) i, Path.profile (Path.lift _ hj) i⟫) =
      ∑' i, profile η f i * profile η e i := by
    apply tsum_congr
    intro i
    simp [Path.profile_lift, mul_comm]
  rw [heq] at h
  rw [mul_assoc, tolerance, neg_div, ← Path.scale]
  exact h

/-- The local estimates and regrouping for the two-trace remainder. -/
def DiagramBounds (p : ℕ) (η : Param ℓ) (e : Triple ℓ) (L : ℕ)
    (ν K J : ℝ) (G : Set (Vertex n ℓ)) : Prop :=
  ∀ v ∈ G, ∀ w ∈ directionEvent p (tolerance n),
    let H := Path.normalized (testMatrix η e L v.1.2)
    let X := loadingVector v
    let U := unitDirection w
    ∃ (ρ : Type) (D : ResidualTerms ρ),
      scoreRemainder (testM n) (fun _ => 1) H
        (shift (cycleScale (Fin n) (Fin p)) ν X U) (signal H ν X U) =
          signedResidualSum D (testM n) ∧
      ResidualBounds D n (testM n) 2 2 K J (Real.log n)

theorem remainder_of_diagrams (hK : 0 ≤ K) (hJ : 0 ≤ J) :
    ∀ᶠ n : ℕ in atTop, ∀ (p L : ℕ) (G : Set (Vertex n ℓ)),
      DiagramBounds p η e L ν K J G → RemainderBound p η e L ν 1 G := by
  let a (n : ℕ) := cycleError (testM n) n (Real.log n)
  have ha : Tendsto a atTop (𝓝 0) := testM_decay 2
  have hc := ha.const_mul (27 * (countConstant (4*K*J) * (2:ℝ)^5))
  rw [mul_zero] at hc
  filter_upwards [eventually_ge_atTop 1, testTime_tendsto.eventually (eventually_ge_atTop 0),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1),
    ha.eventually (ge_mem_nhds zero_lt_one),
    hc.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))]
    with n hn ht hl hsmall hc'
  intro p L G h v hv w hw
  obtain ⟨ρ,D,hsum,hd⟩ := h v hv w hw
  have hs : 27 * (countConstant (4*K*J) * (2:ℝ)^5 * a n) ≤ 1/2 := by
    simpa only [mul_assoc] using hc'
  have hsum' := signedResidualSum_bound hd hn hl hsmall hK hJ hs
  dsimp only
  rw [hsum]
  refine (le_abs_self _).trans (hsum'.trans ?_)
  unfold a at hs
  linarith only [hs, ht]

end GraphClustering.PairTest
end
