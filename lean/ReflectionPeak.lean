module

public import ReflectionMesh

/-! A measurable version of the maximum on a compact interval. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}
variable {f : ℝ≥0 → ℝ}


def maximum (f : ℝ≥0 → ℝ) (s t : ℝ≥0) := sSup (f '' Set.Icc s t)

theorem maximum_spec (hst : s ≤ t) (hf : ContinuousOn f (Set.Icc s t)) :
    IsGreatest (f '' Set.Icc s t) (maximum f s t) := by
  obtain ⟨x,hx,hh⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hst) hf
  have h : IsGreatest (f '' Set.Icc s t) (f x) := by
    refine ⟨⟨x,hx,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hh hy
  rwa [maximum,h.csSup_eq]

theorem point_le (hf : ContinuousOn f (Set.Icc 0 T)) (ht : t ≤ T) :
    f t ≤ maximum f 0 T :=
  (maximum_spec (bot_le : (0 : ℝ≥0) ≤ T) hf).2 ⟨t,⟨bot_le,ht⟩,rfl⟩

abbrev Index := Σ n : ℕ, Fin (n+1)

def snap (T : ℝ≥0) (f : ℝ≥0 → ℝ) := ⨆ i : Index, f (node T i.1 i.2)

theorem snap_meas (T : ℝ≥0) : Measurable (snap T) :=
  Measurable.iSup fun _ => measurable_pi_apply _

theorem maximum_eq (hT : 0 < T) (hf : ContinuousOn f (Set.Icc 0 T)) :
    maximum f 0 T = snap T f := by
  let g := fun i : Index => f (node T i.1 i.2)
  have hu (i : Index) : g i ≤ maximum f 0 T :=
    point_le hf (node_lt hT (Nat.le_of_lt_succ i.2.isLt)).le
  have hb : BddAbove (Set.range g) := ⟨_,Set.forall_mem_range.mpr hu⟩
  change _ = ⨆ i, g i
  refine le_antisymm ?_ (ciSup_le hu)
  obtain ⟨t,ht,ht'⟩ := (maximum_spec hT.le hf).1
  rw [← ht']
  obtain ⟨k,hk,htk⟩ := mesh_approx hT ht.2
  have hh := (hf t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨htk,Eventually.of_forall fun n => ⟨bot_le,(node_lt hT (hk n)).le⟩⟩)
  exact le_of_tendsto hh (Eventually.of_forall fun n =>
    le_ciSup hb ⟨n,⟨k n,Nat.lt_succ_of_le (hk n)⟩⟩)

def peak (X : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) := maximum (X · ω) 0 T

theorem peak_eq (hT : 0 < T) (hc : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc 0 T)) :
    peak X T =ᵐ[P] fun ω => snap T (X · ω) :=
  hc.mono fun _ h => maximum_eq hT h

theorem peak_meas (hT : 0 < T) (hc : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc 0 T))
    (hm : ∀ t, AEMeasurable (X t) P) : AEMeasurable (peak X T) P :=
  (AEMeasurable.iSup (fun i : Index => hm (node T i.1 i.2))).congr (peak_eq hT hc).symm

theorem steps_small (hT : 0 < T) (hf : ContinuousOn f (Set.Icc 0 T)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ k : ℕ, 0 < k → k ≤ n →
      f (node T n k) - f (node T n (k-1)) < ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε he
  have ht : Tendsto (fun n : ℕ => (T:ℝ) * (1 / ((n:ℝ)+1))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T:ℝ)
  filter_upwards [ht.eventually_lt_const hδ] with n hn
  intro k hk hkn
  have hj := (Nat.sub_le k 1).trans hkn
  have hdist := h _ ⟨bot_le,(node_lt hT hkn).le⟩ _ ⟨bot_le,(node_lt hT hj).le⟩
    ((node_prev hk).trans_lt hn)
  rw [Real.dist_eq] at hdist
  exact (le_abs_self _).trans_lt hdist

end GraphClustering.Reflection
end
