module

public import ProbeFrame

/-! Measurable selection of the first usable coordinate at a zero denominator. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {I J : Type} [Fintype I] [Fintype J]

variable {i : ℕ} {w : ℕ → V I}

def coordinate (P : End I) : List I → V I
  | [] => 0
  | k :: ks => if P (EuclideanSpace.single k 1) = 0 then coordinate P ks
                else P (EuclideanSpace.single k 1)

theorem coordinate_measurable (l : List I) : Measurable (fun P : End I => coordinate P l) := by
  induction l with
  | nil => exact measurable_const
  | cons k l ih =>
    have h : Measurable (fun P : End I => P (EuclideanSpace.single k 1)) :=
      ContinuousLinearMap.measurable_apply _
    simp only [coordinate]
    exact Measurable.ite (measurableSet_eq_fun h measurable_const) ih h

theorem coordinate_nonzero (P : End I) (l : List I) {k : I} (hk : k ∈ l)
    (h : P (EuclideanSpace.single k 1) ≠ 0) : coordinate P l ≠ 0 := by
  induction l with
  | nil => simp at hk
  | cons a l ih =>
    rw [coordinate]
    split
    · rename_i ha
      exact ih ((List.mem_cons.mp hk).resolve_left (by rintro rfl; contradiction))
    · assumption

theorem Frame.coordinate_free (hw : Frame i w) (l : List I) :
    coordinate (cut i w) l ∈ free i w := by
  induction l with
  | nil => intro k _; simp [coordinate]
  | cons a l ih =>
    rw [coordinate]
    split
    · exact ih
    · exact hw.image _

def unitize (x : V I) := ‖x‖⁻¹ • x

theorem unitize_unit {x : V I} (hx : x ≠ 0) : ‖unitize x‖ = 1 := by
  rw [unitize, norm_smul, Real.norm_eq_abs, abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]

theorem unitize_free {x : V I} (hx : x ∈ free i w) : unitize x ∈ free i w := by
  intro k hk
  rw [unitize, real_inner_smul_right,hx k hk,mul_zero]

variable {n : ℕ}

def normalize (i : ℕ) (w : ℕ → V (Fin n)) (x : V (Fin n)) :=
  unitize (if x = 0 then coordinate (cut i w) (List.finRange n) else x)

theorem normalize_measurable (i : ℕ) :
    Measurable (Function.uncurry (normalize (n := n) i)) := by
  have h : Measurable (fun p : (ℕ → V (Fin n)) × V (Fin n) =>
      if p.2 = 0 then coordinate (cut i p.1) (List.finRange n) else p.2) :=
    Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
      ((coordinate_measurable (List.finRange n)).comp ((cut_continuous (I := Fin n) i).measurable.comp measurable_fst))
      measurable_snd
  exact h.norm.inv.smul h

theorem normalize_eq {w : ℕ → V (Fin n)} {x : V (Fin n)} (hx : x ≠ 0) :
    normalize i w x = ‖x‖⁻¹ • x := by rw [normalize, ite_eq_right hx,unitize]

theorem normalize_spec {w : ℕ → V (Fin n)} {x : V (Fin n)} (hw : Frame i w)
    (hi : i < n) (hx : x ∈ free i w) :
    normalize i w x ∈ free i w ∧ ‖normalize i w x‖ = 1 := by
  unfold normalize
  split
  · obtain ⟨k,hk⟩ := hw.nonzero (by simpa using hi)
    exact ⟨unitize_free (hw.coordinate_free _),
      unitize_unit (coordinate_nonzero _ _ (List.mem_finRange k) hk)⟩
  · exact ⟨unitize_free hx,unitize_unit (by assumption)⟩

end GraphClustering.Probe
end
