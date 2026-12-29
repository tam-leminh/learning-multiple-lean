module

public import GraphAverage
public import GraphRetain
public import GraphSearch
public import MatrixSearchGeneralLimit

/-! The uniform graph error probability for the search in Appendix I. The search uses its fitted profile lists at every level, including levels beyond the analysis horizon. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}
variable {B₁ B₂ b α : ℝ} {levels : ℕ → ℝ} {k : ℕ} {S : CandidateNet.Setup F B₁}
variable [NeZero m]


def error (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given) (P : Population ℓ)
    (t : ℝ) : Set (GraphSearch.Obs m n p ℓ) :=
  {y | t < |GraphSearch.estimate S B₂ g (CandidateNet.supplied g P) y - P.covariance|}

theorem measurable_error (S : CandidateNet.Setup F B₁) (B₂ : ℝ) (g : Cube.Given)
    (P : Population ℓ) (t : ℝ) : MeasurableSet (error (m := m) (n := n) (p := p) S B₂ g P t) :=
  measurableSet_lt measurable_const (continuous_abs.measurable.comp
    ((GraphSearch.measurable_estimate S B₂ g _).sub measurable_const))

def searchRisk (m : ℕ) [NeZero m] (S : CandidateNet.Setup F B₁) (B₂ : ℝ)
    (g : Cube.Given) (b : ℝ) (n : ℕ) (l t : ℝ) : ℝ≥0∞ :=
  ⨆ p, ⨆ _ : Probe.Side n p b, ⨆ P, ⨆ _ : P ∈ F.atLevel l,
    (law P m n p).prod (iid m (coins n)) (complete F ⁻¹' error S B₂ g P t)

theorem searchRisk_antitone (m : ℕ) [NeZero m] (S : CandidateNet.Setup F B₁) (B₂ : ℝ)
    (g : Cube.Given) (b : ℝ) (n : ℕ) (l : ℝ) :
    Antitone (searchRisk m S B₂ g b n l) := by
  intro t u h
  exact iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ => iSup_mono fun _ =>
    measure_mono fun _ hy => lt_of_le_of_lt h hy

theorem searchRisk_bound (S : CandidateNet.Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hm : m = 2 * Cube.dimension ℓ g) (hb : 1 ≤ b)
    (hA : 0 < A) (hw : CandidateNet.Window levels A) (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, searchRisk m S B₂ g b n (levels n) (exp (-α * clock (levels n) n)) ≤
      ENNReal.ofReal ((2 / π) * arcsin √α + δ) := by
  obtain ⟨C,K,hC,hK,cost,hcost,hr⟩ := GraphRetain.retain m S hB hB' hb hA hw g
  have hq := GraphSearch.conditional_bound S B₂ g hm hC hK hA hw hα hα' (half_pos hδ)
  have hc := MatrixSearch.General.cost_plus_arc hcost α hδ
  filter_upwards [hr, hq, hc, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (4*F.R^2/F.δ))] with n hret hcond hcost' hn
  refine iSup_le fun p => iSup_le fun hs => iSup_le fun P => iSup_le fun hP => ?_
  let _ : NeZero p := ⟨hs.hp.ne'⟩
  obtain ⟨hprob,E,hE,he,hgood⟩ := hret p hs P hP
  have hz : IsProbabilityMeasure (Cycle.ScaleData.law m n p) :=
    Coupling.blocks_prob (Fin m) n (Fin p)
  apply le_trans _ hcost'
  apply transfer F F.positive (F.box P.η hP.1) hn (measurable_error S B₂ g P _) hE he
  intro x hx
  obtain ⟨hqual,hctl⟩ := hgood x hx
  have h := hcond P hP (fun i => (x i).2) (fun i => (x i).1.ofLp) hqual hctl
  rw [measureReal_def] at h
  exact ((ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top (Cycle.ScaleData.law m n p) _)).mpr h).le

/-- Lemma 7(i) for the search using the degree fit, the auxiliary draws and the observed matrices. -/
theorem lemma7_i (S : CandidateNet.Setup F B₁) (hB : B₁ < B₂) (hB' : B₂ < 1)
    (hm : m = 2 * Cube.dimension ℓ g) (hb : 1 ≤ b)
    (hA : 0 < A) (hw : CandidateNet.Window levels A) (hα : 0 < α) (hα' : α < 1) :
    limsup (fun n => searchRisk m S B₂ g b n (levels n) (exp (-α * clock (levels n) n))) atTop ≤
      ENNReal.ofReal ((2 / π) * arcsin √α) :=
  MatrixSearch.General.limsup_arc (α := α) fun _ hδ =>
    searchRisk_bound S hB hB' hm hb hA hw hα hα' hδ

end GraphClustering.GraphSample
end
