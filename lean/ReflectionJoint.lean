module

public import ReflectionBrownian

/-! The joint law of the centered maxima on the two sides of a deterministic split. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}
variable {f : ℝ≥0 → ℝ}


def later (W : ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) := W (s+t) ω - W s ω

theorem peak_indep (h : IsBrownianReal W P) (hs : 0 < s) (ht : 0 < t) :
    IndepFun (peak (back W s) s) (peak (later W s) t) P := by
  let reverse := fun w : Set.Iic s → ℝ => fun u : ℝ≥0 =>
    w ⟨s-u,Set.mem_Iic.mpr tsub_le_self⟩ - w ⟨s,Set.mem_Iic.mpr le_rfl⟩
  have hr : Measurable reverse :=
    Measurable.of_eval fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _)
  have hi := (h.indepFun_shift s).symm.comp ((snap_meas s).comp hr) (snap_meas t)
  exact hi.congr (peak_eq hs (backward h hs).cont).symm
    (peak_eq ht (forward (h.shift s) ht).cont).symm

theorem peak_joint (h : IsBrownianReal W P) (hs : 0 < s) (ht : 0 < t) :
    HasLaw (fun ω => (peak (back W s) s ω,peak (later W s) t ω))
      ((folded s).prod (folded t)) P := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  exact (peak_indep h hs ht).hasLaw_prod (back_max h hs) (brownian_max (h.shift s) ht)

theorem maximum_change {g : ℝ≥0 → ℝ} {a b : ℝ≥0} {c : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g) (φ : ℝ≥0 → ℝ≥0)
    (he : φ '' Set.Icc 0 T = Set.Icc a b)
    (hh : ∀ t, g t = f (φ t) - c) :
    maximum g 0 T = maximum f a b - c := by
  have h₁ := maximum_spec (s := 0) (bot_le : (0:ℝ≥0) ≤ T) hg.continuousOn
  have h₂ := maximum_spec hab hf.continuousOn
  apply le_antisymm
  · obtain ⟨t,ht,ht'⟩ := h₁.1
    rw [← ht',hh]
    exact sub_le_sub_right (h₂.2 (Set.mem_image_of_mem f
      (he ▸ Set.mem_image_of_mem φ ht))) c
  · obtain ⟨u,hu,hu'⟩ := h₂.1
    rw [← he] at hu
    obtain ⟨t,ht,rfl⟩ := hu
    rw [← hu',← hh]
    exact h₁.2 (Set.mem_image_of_mem _ ht)

theorem back_maximum (hf : Continuous f) (s : ℝ≥0) :
    maximum (fun t => f (s-t) - f s) 0 s = maximum f 0 s - f s := by
  refine maximum_change bot_le hf (by fun_prop) (fun t => s-t) ?_ (fun _ => rfl)
  ext t
  constructor
  · rintro ⟨u,_,rfl⟩
    exact ⟨bot_le,tsub_le_self⟩
  · intro ht
    exact ⟨s-t,⟨bot_le,tsub_le_self⟩,tsub_tsub_cancel_of_le ht.2⟩

theorem later_maximum (hf : Continuous f) (hst : s ≤ t) :
    maximum (fun u => f (s+u) - f s) 0 (t-s) = maximum f s t - f s := by
  refine maximum_change hst hf (by fun_prop) (fun u => s+u) ?_ (fun _ => rfl)
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨le_add_right le_rfl,(add_le_add_right hu.2 s).trans_eq (add_tsub_cancel_of_le hst)⟩
  · intro hv
    exact ⟨v-s,⟨bot_le,tsub_le_tsub_right hv.2 s⟩,add_tsub_cancel_of_le hv.1⟩

def before (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) := peak W s

def after (W : ℝ≥0 → Ω → ℝ) (s T : ℝ≥0) (ω : Ω) := maximum (W · ω) s T

theorem centered_maxima (h : IsBrownianReal W P) (hs : 0 < s) (hst : s < T) :
    HasLaw (fun ω => (before W s ω - W s ω,after W s T ω - W s ω))
      ((folded s).prod (folded (T-s))) P := by
  apply (peak_joint h hs (tsub_pos_of_lt hst)).congr
  filter_upwards [h.cont] with ω hω
  exact Prod.ext (back_maximum hω s).symm (later_maximum hω hst.le).symm

end GraphClustering.Reflection
end
