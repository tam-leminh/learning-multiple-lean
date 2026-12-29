module

public import GraphInputsEligibility

/-! Reindex the simultaneous path bounds by the trial triples and their
reference laws. The mixed trace approximation uses two profile moves
to express both ends in terms of the common list. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.GraphInputs

open Degree LocalLaw PairTest CandidateNet Inference Real Matrix
open scoped RealInnerProductSpace Classical

variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {η ξ θ : Param ℓ} {P : Population ℓ}
  {δ R τ B B₁ B₂ C D c A K b l : ℝ} {e f : Triple ℓ} {v : Vertex n ℓ} {w : Fin p → ℝ}

abbrev Trial (F : Classes ℓ) (B₁ : ℝ) (P : Population ℓ) (ξ : Param ℓ) :=
  {u : Triple ℓ × Param ℓ // Entry F B₁ P ξ u.2 u.1}

def lower (F : Classes ℓ) := min (floorNorm F) (4/2)

def discrepancy (F : Classes ℓ) (D c : ℝ) :=
  max (2 * Path.signalFactor D (lower F) * c + 4) (Path.traceFactor (lower F) * c + 2)

theorem Linked.bounds (h : Linked F B₁ B₂ P ξ v) (hv : v ∈ Good F B₁ B₂ D c C P) :
    Path.MixedBounds
      (fun i : Trial F B₁ P ξ => rawMatrix F B₂ v.1.2.1 v.1.2.2 i.val.1) (X v)
      (initial P.η P.triple) (fun i => initial (fit F v.1.2.1) i.val.1)
      P.ν (P.ν^2 * P.Phi) D (lower F) (c * Path.scale n) := by
  have hm := hv.1
  simp only [Path.Basis.walkSuccess,Set.mem_ofPred_eq,Path.mixedEvent] at hm
  let j (i : Trial F B₁ P ξ) :
      {e // Path.Basis.Eligible P.η (fit F v.1.2.1) (cut B₁ B₂) 4 (floorNorm F) e} :=
    ⟨_,h.eligible _ _ i.property⟩
  exact ⟨fun i => hm.z (j i), fun i => hm.positive (j i), fun i => hm.symm (j i),
    fun i => hm.trace (j i), fun i => hm.openForm (j i), fun i k => hm.mixed (j i) (j k),
    fun i => hm.moments (j i)⟩

theorem direction_dot (w : Fin p → ℝ) : direction w ⬝ᵥ direction w = w ⬝ᵥ w / p := by
  simp only [direction, dotProduct, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg p),
    ← sum_div]

theorem Linked.signal (h : Linked F B₁ B₂ P ξ v) (hv : v ∈ Good F B₁ B₂ D c C P)
    (hn : 0 < n) (hl : P.ν^2 * P.Phi = l) (hl' : l ≤ 2)
    (hw : |w ⬝ᵥ w / p - 1| ≤ Path.scale n)
    (he : Entry F B₁ P ξ η e) :
    |Cycle.signal (H F B₂ v e) P.ν (X v) (direction w) - √l * affinity P η e| ≤
      discrepancy F D c * Path.scale n := by
  let i : Trial F B₁ P ξ := ⟨(e,η),he⟩
  let o : Trial F B₁ P ξ := ⟨(P.triple,P.η),.inl ⟨rfl,rfl⟩⟩
  have hs : 0 < ‖initial P.η P.triple‖ := by
    by_contra! hz
    have hz' := norm_eq_zero.mp (hz.antisymm (norm_nonneg _))
    have hu : ‖Path.profile (initial P.η P.triple)‖ = 1 :=
      h.unit _ _ (.inl ⟨rfl,rfl⟩)
    simp [hz',Path.profile] at hu
  have hi : 0 < ‖initial (fit F v.1.2.1) e‖ :=
    (mul_pos (by norm_num) (floorNorm_pos F)).trans_le (h.eligible _ _ he).2.1
  have hlam : √(P.ν^2 * P.Phi) ≤ 2 := sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  have hu : |direction w ⬝ᵥ direction w - 1| ≤ Path.scale n := by rwa [direction_dot]
  have ha : 2 * Path.signalFactor D (lower F) * (c * Path.scale n) + 4 * Path.scale n ≤
      discrepancy F D c * Path.scale n := by
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Replicate.scale_pos hn).le
  have hb : Path.traceFactor (lower F) * (c * Path.scale n) + 2 * Path.scale n ≤
      discrepancy F D c * Path.scale n := by
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Replicate.scale_pos hn).le
  rw [← hl]
  exact (Cycle.ScaleData.accurate_of_mixed (h.bounds hv) P.strength.le
    (i := i) (o := o) (g := image η e) hs hi hlam (h.close _ _ he)
    (h.close _ _ (.inl ⟨rfl,rfl⟩)) hu (Replicate.scale_upper hn) ha hb).signal

theorem Linked.mixed (h : Linked F B₁ B₂ P ξ v) (hv : v ∈ Good F B₁ B₂ D c C P)
    (hn : 0 < n) (he : Entry F B₁ P ξ η e) (hf : Entry F B₁ P ξ θ f) :
    |Path.innerTrace (H F B₂ v e) (H F B₂ v f) - ⟪image η e, image θ f⟫| ≤
      discrepancy F D c * Path.scale n := by
  let ρ := fit F v.1.2.1
  have hm : |Path.innerTrace (H F B₂ v e) (H F B₂ v f) - ⟪image ρ e, image ρ f⟫| ≤
      Path.traceFactor (lower F) * (c * Path.scale n) :=
    (h.bounds hv).mixed ⟨(e,η),he⟩ ⟨(f,θ),hf⟩
  have h₁ : |⟪image ρ e,image ρ f⟫ - ⟪image η e,image ρ f⟫| ≤ Path.scale n := by
    rw [← inner_sub_left]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h.localUnit _ _ hf,mul_one]
    exact h.close _ _ he
  have h₂ : |⟪image η e,image ρ f⟫ - ⟪image η e,image θ f⟫| ≤ Path.scale n := by
    rw [← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h.unit _ _ he,one_mul]
    exact h.close _ _ hf
  refine (abs_sub_le _ _ _).trans ((add_le_add hm
    ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂))).trans ?_)
  rw [← two_mul, ← mul_assoc, ← add_mul]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Replicate.scale_pos hn).le

theorem Linked.moments (h : Linked F B₁ B₂ P ξ v) (hv : v ∈ Good F B₁ B₂ D c C P)
    (hn : 0 < n) (he : Entry F B₁ P ξ η e) :
    ((H F B₂ v e)^4).trace ≤ Path.momentCap D (lower F) * n ∧
    Path.length (H F B₂ v e *ᵥ X v) ≤ Path.momentCap D (lower F) := by
  let Y := H F B₂ v e
  let i : Trial F B₁ P ξ := ⟨(e,η),he⟩
  have hm : Path.length (Y *ᵥ X v) + Path.length (Y^2 *ᵥ X v) + (Y^4).trace / n ≤
      Path.momentCap D (lower F) := (h.bounds hv).moments i
  have hy : Y.IsSymm := (h.bounds hv).symm i
  have htr : 0 ≤ (Y^4).trace := by
    rw [show 4 = 2*2 by rfl, pow_mul, Path.trace_sq _ (hy.pow 2)]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [← div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    exact le_trans (le_add_of_nonneg_left (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) hm
  · exact le_trans (le_add_of_nonneg_right (sqrt_nonneg _))
      ((le_add_of_nonneg_right (div_nonneg htr (Nat.cast_nonneg _))).trans hm)

end GraphClustering.GraphInputs
end
