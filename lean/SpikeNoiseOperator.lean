module

public import SpikeNoiseCompare

/-! Compact subsets of the strict norm exceedance event have finite covers by bilinear tests. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.Spike

open GraphClustering.Probe InnerProductSpace ContinuousLinearMap

variable {n p : ℕ} {ι : Type} [Fintype ι] {s L ε t : ℝ}

theorem compact_cover_real {X I : Type} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] [μ.Regular] {A : Set X} (ho : IsOpen A)
    (U : I → Set X) (hU : ∀ i, IsOpen (U i)) (hc : A ⊆ ⋃ i, U i)
    (ht : 0 ≤ t) (h : ∀ s : Finset I, μ.real (⋃ i : s, U i) ≤ t) :
    μ.real A ≤ t := by
  rw [← ENNReal.ofReal_le_ofReal_iff ht,ofReal_measureReal,ho.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hk => ?_
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U hU (hK.trans hc)
  refine (measure_mono (show K ⊆ ⋃ i : s, U i from ?_)).trans ?_
  · intro x hx
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hs hx)
    obtain ⟨hmem,hw⟩ := Set.mem_iUnion.mp hi
    exact Set.mem_iUnion.mpr ⟨⟨i,hmem⟩,hw⟩
  exact (ofReal_measureReal (measure_ne_top μ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (h s))

theorem op_norm_test {J : Op n} (hJ : Sym J) {z : Entries n p} (ht : 0 ≤ t)
    (hz : t < ‖J.comp (matrix z)‖) : ∃ i, z ∈ high J t i := by
  by_contra! h
  apply hz.not_ge
  refine opNorm_le_bound _ ht fun y => ?_
  change ‖J (matrix z y)‖ ≤ _
  by_cases hy : y = 0
  · simp [hy]
  by_cases hx : J (matrix z y) = 0
  · rw [hx,norm_zero]
    positivity
  have hy' := norm_pos_iff.mpr hy
  have hx' := norm_pos_iff.mpr hx
  let i : Index n p := ⟨‖J (matrix z y)‖⁻¹ • J (matrix z y), ‖y‖⁻¹ • y,
    norm_smul_inv_norm (𝕜 := ℝ) hx, norm_smul_inv_norm (𝕜 := ℝ) hy⟩
  have hh : ⟪matrix z i.y,J i.x⟫ ≤ t := le_of_not_gt (h i)
  have he : ⟪matrix z i.y,J i.x⟫ = ⟪J (matrix z i.y),i.x⟫ := (hJ _ _).symm
  rw [he] at hh
  simp only [i, map_smul, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hh
  field_simp at hh
  linarith

theorem op_norm_compare (b : OrthonormalBasis (Fin n) ℝ (E n)) {C J : Op n}
    {c : Fin n → ℝ} (hs : 0 < s) (hc : ∀ i, 0 ≤ c i) (hC : Diagonal C b c)
    (hJ : Diagonal J b (fun i => √(c i/(1+s*c i)))) (ht : 0 ≤ t) :
    (noise (Fin n) (Fin p)).real {G | t < ‖J.comp G‖} ≤
      2 * ((stdGaussian (E p)).prod (stdGaussian (E n))).real (comparison C p s t) := by
  have hp : MeasurePreserving matrix (stdGaussian (Entries n p)) (noise (Fin n) (Fin p)) :=
    ⟨matrix_continuous.measurable,rfl⟩
  have ho : IsOpen {G : Mat (Fin n) (Fin p) | t < ‖J.comp G‖} :=
    isOpen_lt continuous_const (continuous_const.clm_comp continuous_id).norm
  rw [← hp.measureReal_preimage ho.measurableSet.nullMeasurableSet]
  refine compact_cover_real (ho.preimage matrix_continuous) (high J t) (high_open J t)
    (fun z hz => Set.mem_iUnion.mpr (op_norm_test hJ.sym ht hz)) (by positivity) ?_
  exact fun u => finite_tail b hs hc hC hJ (fun i : u => i.1) t

end GraphClustering.Spike
end
