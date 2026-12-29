module

public import GraphRandomRule

/-! One finite-bit procedure achieves the upper arcsine limit uniformly across levels. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphApprox GraphClustering.Path.Color GraphClustering.GraphSample
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphRandom

variable {ℓ n m p k j : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {B₁ B₂ δ A D b α R K C l t : ℝ} {g : Cube.Given} {levels : ℕ → ℝ}
variable {S : CandidateNet.Setup F B₁}
variable [NeZero m]


theorem transfer (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given)
    (hrel : Reliable F B₂ k n) (P : Population ℓ) (p : ℕ) (t : ℝ) (hP : P ∈ F.atLevel l)
    (hn : 4 * F.R^2 / F.δ ≤ n)
    [hprob : IsProbabilityMeasure (Path.Basis.walkLaw (n := n) P (CandidateNet.fit F))]
    {E : Set (Sources m n p ℓ)} (hE : MeasurableSet E) {cost ε : ℝ≥0∞}
    (he : iid m (fitted F P n p) Eᶜ ≤ cost)
    (hc : ∀ x ∈ E, ∀ z : Codes m n B₂ k, (∀ i, Accurate F B₂ (x i).2 (colors z i)) →
      Cycle.ScaleData.law m n p (display P x ⁻¹' miss S B₂ g P t z) ≤ ε) :
    failure (law P m n p) (rule S B₂ g k (CandidateNet.supplied g P) n p) P.covariance t ≤
      cost + allowance m n + allowance m n + BitPosterior.cost m n ℓ + ε := by
  have : IsProbabilityMeasure (fitted F P n p) := by unfold fitted; infer_instance
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  obtain ⟨U,hu,ha,hacc⟩ := hrel m p l P hP hprob
  refine (averaged S B₂ g k P p t hP hn).trans ?_
  rw [add_right_comm _ (BitPosterior.cost ..), add_assoc (cost + _)]
  apply add_le_add_left
  have hbad : iid m (fitted F P n p) (E ∩ U)ᶜ ≤ cost + allowance m n := by
    rw [Set.compl_inter]
    exact (measure_union_le _ _).trans (add_le_add he ha)
  refine integral_good _ _ (hE.inter hu) hbad ?_ ?_
  · intro x hx
    refine integral_good _ _ ?_ (hacc x hx.2) (hc x hx.1) (fun _ => prob_le_one)
    exact (Set.to_countable _).measurableSet
  · intro x
    exact (lintegral_mono (g := fun _ => (1 : ℝ≥0∞)) fun _ => prob_le_one).trans_eq (by simp)

theorem arc (S : CandidateNet.Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hm : m = 2 * Cube.dimension ℓ g)
    (hrel : ∀ᶠ n in atTop, Reliable F B₂ k n) :
    ArcBound F g (rule (m := m) S B₂ g k) := by
  intro b hb A hA levels hw α hα hα'
  apply MatrixSearch.General.limsup_arc (α := α)
  intro δ hδ
  obtain ⟨C,K,hC,hK,cost,hcost,hr⟩ := GraphApprox.retain m S hB hB' hb hA hw g
  have hq := GraphSweep.conditional_bound S B₂ g hm hC hK hA hw hα hα' (half_pos hδ)
  have ht := ((hcost.add (allowance_zero m)).add (allowance_zero m)).add
    (BitPosterior.cost_zero m ℓ)
  simp only [add_zero] at ht
  have hc := MatrixSearch.General.cost_plus_arc ht α hδ
  filter_upwards [hr,hq,hc,hrel,tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (4*F.R^2/F.δ))] with n hret hcond hprice hbits hn
  refine iSup_le fun p => iSup_le fun hs => iSup_le fun P => iSup_le fun hP => ?_
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  obtain ⟨hprob,E,hE,he,hgood⟩ := hret p hs P hP
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  apply le_trans _ hprice
  apply transfer S B₂ g hbits P p _ hP hn hE he
  intro x hx z hprec
  obtain ⟨hqual,hctl⟩ := hgood x hx
  have h := hcond P hP (fun i => (x i).2) (fun i => (x i).1.ofLp) (colors z) hqual hctl hprec
  rw [measureReal_def] at h
  exact ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (Cycle.ScaleData.law m n p) _)).mpr h).le

end GraphClustering.GraphRandom
end
