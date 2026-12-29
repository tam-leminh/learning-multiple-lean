module

public import GraphRandomBase

/-! Simultaneous color accuracy, with independent graph and conditional bit error allowances. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphApprox GraphClustering.Path.Color
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphRandom

variable {ℓ n m p k j : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {B₁ B₂ δ A D b α R K C l t : ℝ} {g : Cube.Given} {levels : ℕ → ℝ}
variable {S : CandidateNet.Setup F B₁}


def allowance (m n : ℕ) := (m : ℝ≥0∞) * ENNReal.ofReal (n : ℝ)⁻¹

theorem allowance_zero (m : ℕ) : Tendsto (allowance m) atTop (𝓝 0) := by
  have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)).inv_tendsto_atTop
  rw [ENNReal.ofReal_zero] at h
  unfold allowance
  simpa [Function.comp_def] using ENNReal.Tendsto.const_mul (a := (m : ℝ≥0∞)) h (by simp)

theorem per_copy (U : Fin m → Set (Code n B₂ k))
    (hu : ∀ i, one n B₂ k (U i)ᶜ ≤ ENNReal.ofReal (n : ℝ)⁻¹) :
    codes m n B₂ k {z | ∀ i, z i ∈ U i}ᶜ ≤ allowance m n := by
  let miss (i : Fin m) := (fun z : Codes m n B₂ k => z i) ⁻¹' (U i)ᶜ
  refine (measure_mono (t := ⋃ i, miss i) ?_).trans
    ((measure_iUnion_fintype_le _ _).trans ?_)
  · intro x hx
    by_contra h
    exact hx fun i => not_not.mp fun hi => h (Set.mem_iUnion.mpr ⟨i, hi⟩)
  have hh (i : Fin m) : codes m n B₂ k (miss i) ≤ ENNReal.ofReal (n : ℝ)⁻¹ :=
    ((measurePreserving_eval (fun _ => one n B₂ k) i).measure_preimage
      (Set.toFinite (U i)ᶜ).measurableSet.nullMeasurableSet).le.trans (hu i)
  refine (sum_le_sum (fun i _ => hh i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rfl

def Reliable (F : Classes ℓ) (B₂ : ℝ) (k n : ℕ) :=
  ∀ (m p : ℕ) (l : ℝ) (P : Population ℓ), P ∈ F.atLevel l →
    IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)) →
    ∃ U : Set (GraphSample.Sources m n p ℓ), MeasurableSet U ∧
      iid m (GraphSample.fitted F P n p) Uᶜ ≤ allowance m n ∧
      ∀ x ∈ U, codes m n B₂ k {z | ∀ i, Accurate F B₂ (x i).2 (colors z i)}ᶜ ≤ allowance m n

theorem choose (F : Classes ℓ) (h₀ : 0 < B₂) (h₁ : B₂ < 1) :
    ∃ k j : ℕ, ∀ᶠ n : ℕ in atTop,
      BitProgram n (Path.Basis.walkCutoff n B₂) k j ∧ Reliable F B₂ k n := by
  obtain ⟨d,k,j,h⟩ := polynomial_bit_approximation (half_pos F.positive) (F.R+1) h₀ h₁ 1
  refine ⟨k,j,?_⟩
  filter_upwards [h, eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*(F.R+1)^2/(F.δ/2)))] with n hh hn hsize
  let L := Path.Basis.walkCutoff n B₂
  obtain ⟨ha,hb,hprogram⟩ := hh L (Path.Basis.walkCutoff_spec n h₀ h₁).2.2
  refine ⟨hprogram,?_⟩
  intro m p l P hP hprob
  let G := refused (n := n) L ((F.R+1)^2/(F.δ/2)) ((n : ℝ)^d)
  let W := Path.Basis.walkLaw (n := n) P (CandidateNet.fit F)
  let V := {v : Vertex n ℓ | v.1.2.1 ∈ G}
  have hmeas : MeasurableSet V := (Set.toFinite G).measurableSet.preimage
    (measurable_fst.comp (measurable_snd.comp measurable_fst))
  have hbox := NetFit.enlarge F.positive (F.box _ hP.1)
  have hτ : |P.τ| ≤ 1 := hP.2.1.2.trans ((F.stop _ hP.1).trans F.strong_lt.le)
  have hv : W V ≤ ENNReal.ofReal (n : ℝ)⁻¹ := by
    rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)]
    change W.real V ≤ _
    rw [Path.Basis.walkLaw_graph (half_pos F.positive) hbox
      (CandidateNet.fit_box F hn) hsize G,refused_avg]
    simpa only [Real.rpow_neg_one] using ha ℓ P.η P.τ hbox hτ
  let U := (Set.univ : Set (Probe.E p)) ×ˢ Vᶜ
  refine ⟨{x | ∀ i, x i ∈ U},?_,?_,?_⟩
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (MeasurableSet.univ.prod hmeas.compl).preimage (measurable_pi_apply i)
  · unfold GraphSample.fitted
    refine GraphRetain.iid_retain m (MeasurableSet.univ.prod hmeas.compl) ?_
    change ((stdGaussian (Probe.E p)).prod W) Uᶜ ≤ _
    have hc : stdGaussian (Probe.E p) Set.univᶜ ≤ 0 := by simp
    simpa only [zero_add] using GraphRetain.prod_retain hc
      (show W Vᶜᶜ ≤ ENNReal.ofReal (n : ℝ)⁻¹ by simpa using hv)
  intro x hx
  apply per_copy (fun i => {z | Accurate F B₂ (x i).2 (bitDraws z)})
  intro i
  have hg : (x i).2.1.2.1 ∉ G := (hx i).2
  have hg' := not_or.mp hg
  have hp := hb _ (not_not.mp hg'.1) hg'.2 ℓ _ (CandidateNet.fit_box F hn (x i).2.1.2.1) (x i).2.1.2.2
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity), ← measureReal_def,
    one, fair_avg]
  simp only [Real.rpow_neg_one] at hp
  simpa only [Accurate,Path.Approx.Accurate,Set.mem_compl_iff,Set.mem_ofPred_eq,
    not_forall,exists_prop,not_le] using hp

end GraphClustering.GraphRandom
end
