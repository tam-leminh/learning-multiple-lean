module
public import PathWalkThree
public import PathWalkDeltaPoly
public import PathWalkPower
public import PathWalkIntegrated

/-! The deletion estimate (44) for every individual coefficient of all five statistics. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree GraphClustering.Path.Basis Finset MeasureTheory Filter
open scoped Classical


variable {ℓ n L j b D : ℕ} [NeZero ℓ] {δ R B τ C : ℝ} {η : Param ℓ}
  {Q : Fin ℓ → Measure ℝ} [∀ i, IsProbabilityMeasure (Q i)]

theorem loss_at (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n) (hB : 0 < B) (hb : 0 < b)
    (hi : Integrated η τ Q n)
    (hc : Budget η τ B Q n L (2*b*(j+1)) (4^(2*b)) C)
    (opened : Bool) {W : ℝ} (hW : 1 ≤ W) (hw : maskCost (j+1) (2*b) C ≤ W) :
    LossBounds n η τ Q opened (j+1) D L (Pattern.interactionCap η B) b W := by
  intro r i
  let t := Pattern.interactionCap η B
  have hp : |t| ≤ Pattern.interactionCap η B := (abs_of_pos (Pattern.cap_bounds hδ hη hB).1).le
  have h := moment_poly hi hc hp (delta_controlled (ℓ := ℓ) opened r i)
    (lossPower opened η t r b i)
  have he : ∀ᵐ d ∂Measure.pi (drawLaw η τ Q),
      lossPower opened η t r b i d =
      ((∑ a, poly η (some i) a (fun _ => t) (fun p => delta opened r p i a) d) / n)^(2*b) := by
    filter_upwards [drawGraph_upper (ν := Q) hδ hη ht hn] with d hd
    rw [lossPower,element_sub_erased opened η t r i d hd, (even_two_mul b).pow_abs]
  refine ⟨(h he).1,(h he).2.trans ?_⟩
  rw [div_pow]
  exact div_le_div_of_nonneg_right (hw.trans (le_self_pow₀ hW (by omega))) (by positivity)

def lossConstant (b : ℕ) (C : ℝ) : ℝ :=
  max 1 (max (maskCost 1 (2*b) C) (max (maskCost 2 (2*b) C) (maskCost 4 (2*b) C)))

theorem loss_all (hδ : 0 < δ) (hη : InBox δ R η)
    (ht : |τ| ≤ 1) (hn : 2*R^2/δ ≤ n) (hB : 0 < B) (hb : 0 < b)
    (hi : Integrated η τ Q n)
    (hc : Three η τ B Q n L (fun j => 2*b*j) (fun _ => 4^(2*b)) C) :
    ∀ z ∈ orders, LossBounds n η τ Q z.1 z.2 D L (Pattern.interactionCap η B) b
      (lossConstant b C) := by
  have hl (j : ℕ) (hj : j+1 ∈ ({1,2,4} : Finset ℕ)) (opened : Bool) :
      LossBounds n η τ Q opened (j+1) D L (Pattern.interactionCap η B) b
        (lossConstant b C) := by
    refine loss_at hδ hη ht hn hB hb hi (hc _ hj) opened (le_max_left ..) ?_
    apply le_trans _ (le_max_right ..)
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with h|h|h <;> rw [h]
    · exact le_max_left ..
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  intro z hz
  simp only [orders,mem_insert,mem_singleton] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl
  · exact hl 0 (by decide) _
  · exact hl 1 (by decide) _
  · exact hl 3 (by decide) _
  · exact hl 1 (by decide) _
  · exact hl 3 (by decide) _

end GraphClustering.Path.Walk
end
