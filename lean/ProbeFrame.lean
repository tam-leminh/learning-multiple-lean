module

public import ProbeGaussian
public import Mathlib.Analysis.InnerProductSpace.Trace

/-! Complementary projections for a growing orthonormal family. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {I J : Type} [Fintype I] [Fintype J]

variable {i : ℕ} {w : ℕ → V I}

/-- The trace is a continuous linear function even for a data-dependent matrix. -/
def tr : End I →ₗ[ℝ] ℝ where
  toFun M := LinearMap.trace ℝ (V I) M.toLinearMap
  map_add' M N := (LinearMap.trace ℝ (V I)).map_add M.toLinearMap N.toLinearMap
  map_smul' c M := (LinearMap.trace ℝ (V I)).map_smul c M.toLinearMap

theorem tr_continuous : Continuous (tr (I := I)) := (tr (I := I)).continuous_of_finiteDimensional

theorem tr_one : tr (1 : End I) = (Fintype.card I : ℝ) := by
  change LinearMap.trace ℝ (V I) 1 = _
  rw [LinearMap.trace_one,finrank_euclideanSpace]

theorem tr_rank (x y : V I) : tr (rankOne ℝ x y) = ⟪y,x⟫ := trace_rankOne x y

def cut (i : ℕ) (w : ℕ → V I) : End I :=
  1 - ∑ k ∈ range i, rankOne ℝ (w k) (w k)

def free (i : ℕ) (w : ℕ → V I) := {x | ∀ k < i, ⟪w k,x⟫ = 0}

structure Frame (i : ℕ) (w : ℕ → V I) : Prop where
  unit : ∀ k < i, ‖w k‖ = 1
  ortho : ∀ k < i, ∀ l < i, k ≠ l → ⟪w k,w l⟫ = 0

theorem cut_continuous (i : ℕ) : Continuous (cut (I := I) i) := by
  have he : Continuous (fun x : V I => (rankOne ℝ x : V I →L[ℝ] End I)) :=
    (rankOne ℝ (E := V I) (F := V I)).continuous
  exact continuous_const.sub (continuous_finsetSum (range i)
    (fun k _ => (he.comp (continuous_apply k)).clm_apply (continuous_apply k)))

theorem cut_apply (i : ℕ) (w : ℕ → V I) (x : V I) :
    cut i w x = x - ∑ k ∈ range i, ⟪w k,x⟫ • w k := by
  simp [cut, sum_apply,rankOne_apply]

theorem cut_symm (i : ℕ) (w : ℕ → V I) (x y : V I) :
    ⟪cut i w x,y⟫ = ⟪x,cut i w y⟫ := by
  rw [cut_apply, cut_apply, inner_sub_left, inner_sub_right, sum_inner, inner_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_comm x, mul_comm]

theorem cut_free {x : V I} (hx : x ∈ free i w) : cut i w x = x := by
  rw [cut_apply, sum_eq_zero (fun k hk => by rw [hx k (mem_range.mp hk),zero_smul]),sub_zero]

theorem Frame.tr_cut (hw : Frame i w) :
    tr (cut i w) = Fintype.card I - (i : ℝ) := by
  rw [cut, map_sub, tr_one, map_sum]
  have h : ∑ k ∈ range i, tr (rankOne ℝ (w k) (w k)) = ∑ _ ∈ range i, (1:ℝ) := by
    refine sum_congr rfl fun k hk => ?_
    rw [tr_rank, real_inner_self_eq_norm_sq, hw.unit _ (mem_range.mp hk), one_pow]
  simp [h]

theorem Frame.image (hw : Frame i w) (x : V I) : cut i w x ∈ free i w := by
  intro k hk
  rw [cut_apply,inner_sub_right,inner_sum,sum_eq_single_of_mem k (mem_range.mpr hk)]
  · rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hw.unit k hk]
    simp
  · intro j hj hjk
    rw [real_inner_smul_right,hw.ortho k hk j (mem_range.mp hj) hjk.symm,mul_zero]

theorem Frame.proj (hw : Frame i w) (x : V I) : cut i w (cut i w x) = cut i w x :=
  cut_free (hw.image x)

theorem Frame.invariant (hw : Frame i w) {x y : V I}
    (h : ∀ z ∈ free i w, ⟪x,z⟫ = ⟪y,z⟫) : cut i w x = cut i w y := by
  apply ext_inner_right ℝ
  intro z
  rw [cut_symm,cut_symm (x := y)]
  exact h _ (hw.image z)

theorem Frame.energy (hw : Frame i w) (x : V I) :
    ‖cut i w x‖^2 = ‖x‖^2 - ∑ k ∈ range i, ⟪w k,x⟫^2 := by
  rw [← real_inner_self_eq_norm_sq,cut_symm,hw.proj,cut_apply,inner_sub_right,inner_sum,
    real_inner_self_eq_norm_sq]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_right,real_inner_comm (w k),sq]

theorem Frame.contract (hw : Frame i w) (x : V I) : ‖cut i w x‖ ≤ ‖x‖ := by
  have h := hw.energy x
  have hp : 0 ≤ ∑ k ∈ range i, ⟪w k,x⟫^2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith [norm_nonneg x]

theorem empty_frame (w : ℕ → V I) : Frame 0 w :=
  ⟨by simp, by simp⟩

theorem Frame.extend (hw : Frame i w) {x : V I} (hx : x ∈ free i w) (hn : ‖x‖ = 1) :
    Frame (i+1) (Function.update w i x) := by
  constructor
  · intro k hk
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h|rfl
    · rw [Function.update_of_ne h.ne,hw.unit k h]
    · rw [Function.update_self,hn]
  · intro k hk l hl hkl
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hk|rfl
    · rw [Function.update_of_ne hk.ne]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hl|rfl
      · rw [Function.update_of_ne hl.ne]
        exact hw.ortho k hk l hl hkl
      · rw [Function.update_self,hx _ hk]
    · have hl' : l < k := by omega
      rw [Function.update_self, Function.update_of_ne hl'.ne,real_inner_comm,hx _ hl']

theorem Frame.last (hw : Frame (i+1) w) : w i ∈ free i w :=
  fun k hk => hw.ortho k (by omega) i (by omega) hk.ne

theorem Frame.before (hw : Frame (i+1) w) : Frame i w :=
  ⟨fun k hk => hw.unit k (by omega),
    fun k hk l hl => hw.ortho k (by omega) l (by omega)⟩

theorem free_succ (i : ℕ) (w : ℕ → V I) :
    free (i+1) w ⊆ free i w ∩ {v | ⟪w i,v⟫ = 0} := by
  intro x hx
  exact ⟨fun k hk => hx k (by omega),hx i (by omega)⟩

theorem free_update (i : ℕ) (w : ℕ → V I) (x : V I) :
    free (i+1) (Function.update w i x) ⊆ free i w ∩ {v | ⟪x,v⟫ = 0} := by
  intro y hy
  refine ⟨fun k hk => ?_,?_⟩
  · simpa only [Function.update_of_ne hk.ne] using hy k (by omega)
  · simpa using hy i (Nat.lt_succ_self _)

theorem Frame.nonzero (hw : Frame i w) (hi : i < Fintype.card I) :
    ∃ k : I, cut i w (EuclideanSpace.single k 1) ≠ 0 := by
  by_contra! h
  have hz : cut i w = 0 := by
    ext1 x
    apply PiLp.ext
    intro k
    have he := cut_symm i w x (EuclideanSpace.single k 1)
    rw [h,inner_zero_right, EuclideanSpace.inner_single_right] at he
    simpa using he
  have htr := hw.tr_cut
  rw [hz,map_zero] at htr
  exact (sub_pos.mpr (show (i:ℝ) < Fintype.card I by exact_mod_cast hi)).ne htr

end GraphClustering.Probe
end
