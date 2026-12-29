module

public import PairGrowingVariance
public import PairReduction
public import Proposition3
public import ReplicateGraphForms

/-! The path and direction estimates imply the score hypotheses at the growing cutoff. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real Matrix
open GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest
open GraphClustering.Path GraphClustering.Path.Basis GraphClustering.Replicate GraphClustering.Cycle
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.PairTest

variable {ℓ n p : ℕ} {P : Population ℓ}

private theorem tr_nonnegative {H : Mat n} (h : H.IsSymm) :
    0 ≤ (H^4).trace := by
  have h' := (Matrix.posSemidef_conjTranspose_mul_self (H^2)).trace_nonneg
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, (h.pow 2).eq, ← pow_add] at h'
  exact h'

/-- The bounded fourth moment controls each of the two terms needed
in the score hypotheses. The signal may have either sign. -/
theorem growing_hyp {H : Mat n} {X : Vec n} {ν r K J C : ℝ} {w : Fin p → ℝ}
    (hH : H.IsSymm) (hν : 0 ≤ ν) (hn : 0 < n) (hlog : 1 ≤ log n) (hr : |r| ≤ 1)
    (ht : (H^2).trace = n) (hx : length X ≤ 2)
    (hm : length (H *ᵥ X) + length (H^2 *ᵥ X) + (H^4).trace / n ≤ J)
    (hs : |ν * form H X - r| ≤ K * tolerance n) (hw : w ∈ directionEvent p (tolerance n))
    (hc : 2 ≤ C) (hcν : ν ≤ C) (hcj : J ≤ C) (hck : 2*K+1 ≤ C) :
    Diag.Hyp (testM n) C (log n)
      (⟨H,hH,ν,hν,X,unitDirection w,fun _ => 1⟩ : Coordinate (Fin n) (Fin p)) := by
  have h₁ : 0 ≤ length (H *ᵥ X) := Real.sqrt_nonneg _
  have h₂ : 0 ≤ length (H^2 *ᵥ X) := Real.sqrt_nonneg _
  have h₃ : 0 ≤ (H^4).trace / n := div_nonneg (tr_nonnegative hH) (Nat.cast_nonneg n)
  have hC : C ≤ C * log n := le_mul_of_one_le_right (by linarith) hlog
  have ht' : tolerance n ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)
  refine ⟨by simpa only [Fintype.card_fin] using ht, ?_,hcν,hx.trans hc,?_,?_,?_,?_⟩
  · simp only [Fintype.card_fin]
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp
      (show (H^4).trace / n ≤ C by linarith only [h₁,h₂,hm,hcj])
  · rw [direction_inner]
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    have hu' : |(∑ j : Fin p, (w j)^2) / (p : ℝ) - 1| ≤ tolerance n := hw
    have hu := (abs_le.mp hu').2
    nlinarith only [hc,hu,ht']
  · change length (H *ᵥ X) ≤ C * log n
    linarith only [h₂,h₃,hm,hcj,hC]
  · have h := signal_error hn hr hs hw
    rw [Fintype.card_fin]
    calc
      _ ≤ |r| + |Cycle.signal H ν X (unitDirection w) - r| := by
        simpa only [Coordinate.level,add_sub_cancel] using abs_add_le r (Cycle.signal H ν X (unitDirection w) - r)
      _ ≤ 1 + C * log n * tolerance n := add_le_add hr (h.trans
        (mul_le_mul_of_nonneg_right (hck.trans hC) (by unfold tolerance; positivity)))
  · intro k _
    simpa using (by linarith : (1:ℝ) ≤ C)

/-- For any fixed bound on the joint path moments and any fixed
aspect band the actual score remainder satisfies the testing estimate. -/
theorem growing_remainder {q : ℕ → ℕ} {a : ℕ} {r ν : ℝ}
    (hν : 0 ≤ ν) (hr : |r| ≤ 1) (ha : LocalLaw.Aspect q a) (K J : ℝ) :
    ∀ᶠ n in atTop, ∀ {η : Param ℓ} {e : Triple ℓ} {L : ℕ} {G : Set (Vertex n ℓ)},
      PathBounds η e L ν r K G →
      (∀ v ∈ G, let H := normalized (testMatrix η e L v.1.2)
                 let X := loadingVector v
                 length X ≤ 2 ∧
                 length (H *ᵥ X) + length (H^2 *ᵥ X) + (H^4).trace / n ≤ J) →
      RemainderBound (q n) η e L ν 1 G := by
  let C := max 2 (max ν (max J (max (2*K+1) (a:ℝ))))
  have hh : 2 ≤ C ∧ ν ≤ C ∧ J ≤ C ∧ 2*K+1 ≤ C ∧ (a:ℝ) ≤ C :=
    by simp only [← max_le_iff]; exact le_rfl
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hh
  filter_upwards [growing_variance (by linarith : 1 ≤ C), ha, eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)]
      with n hv hq hn hl
  intro η e L G hpath hm v hmem w hw
  have hp : 0 < q n := Nat.pos_of_ne_zero (fun hzero => by
    have := hq.1
    rw [hzero,mul_zero] at this
    omega)
  have hasp : Diag.Aspect (Fin n) (Fin (q n)) C := by
    constructor <;> simp only [Fintype.card_fin]
    · exact (show (n:ℝ) ≤ a * (q n:ℝ) by exact_mod_cast hq.1).trans
        (mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg _))
    · exact (show (q n:ℝ) ≤ a * (n:ℝ) by exact_mod_cast hq.2).trans
        (mul_le_mul_of_nonneg_right h₅ (Nat.cast_nonneg _))
  obtain ⟨hz,hs⟩ := hpath v hmem
  obtain ⟨hx,hm'⟩ := hm v hmem
  have ht := normalized_trace hz
  have hH : (normalized (testMatrix η e L v.1.2)).IsSymm := normalized_symm (raw_symm _ _ _)
  have hb := growing_hyp hH hν hn hl hr ht hx hm' hs hw h₁ h₂ h₃ h₄
  let A : Coordinate (Fin n) (Fin (q n)) :=
    ⟨_,hH,ν,hν,loadingVector v,unitDirection w,fun _ => 1⟩
  have hr' := hv (q n) hp hasp A hb (fun _ => rfl)
  exact hr'

end GraphClustering.PairTest
end
