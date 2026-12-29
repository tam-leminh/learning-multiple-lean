module

public import GraphQuantile

/-! Sampling from the fitted posterior uses only the observed graph and independent uniform seeds. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Inference GraphClustering.PairTest GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.GraphSample


variable {ℓ n p m : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
variable {δ R B A K C D s t l : ℝ} {η : Param ℓ} {x : Graph n} {g : Cube.Given}


abbrev Seed (n : ℕ) := Fin n → ℝ

def coins (n : ℕ) : Measure (Seed n) := Measure.pi fun _ => unit

instance coins_prob : IsProbabilityMeasure (coins n) := by unfold coins; infer_instance

def row (F : Classes ℓ) (x : Graph n) (i : Fin n) := posterior (CandidateNet.fit F x) (degree x i)

theorem row_nonneg (F : Classes ℓ) (x : Graph n) (i : Fin n) (j : Fin ℓ) :
    0 ≤ row F x i j :=
  (posterior_pos (half_pos F.positive) (CandidateNet.fit_box F
    (Nat.zero_lt_of_lt i.isLt) x) _ j).le

theorem row_total (F : Classes ℓ) (x : Graph n) (i : Fin n) : ∑ j, row F x i j = 1 :=
  posterior_sum (half_pos F.positive) (CandidateNet.fit_box F (Nat.zero_lt_of_lt i.isLt) x) _

def draw (F : Classes ℓ) (x : Graph n) (r : Seed n) (i : Fin n) := sample (row F x i) (r i)

theorem draw_measurable (F : Classes ℓ) (x : Graph n) : Measurable (draw F x) :=
  Measurable.of_eval fun i => (measurable_sample (row_nonneg F x i) (row_total F x i)).comp
    (measurable_pi_apply i)

theorem draw_joint (F : Classes ℓ) :
    Measurable (fun z : Graph n × Seed n => draw F z.1 z.2) :=
  measurable_from_prod_countable_right (draw_measurable F)

def probabilities (F : Classes ℓ) (x : Graph n) (a : Fin n → Fin ℓ) :=
  ∏ i, row F x i (a i)

theorem probabilities_nonneg (F : Classes ℓ) (x : Graph n) (a : Fin n → Fin ℓ) :
    0 ≤ probabilities F x a := prod_nonneg fun i _ => row_nonneg F x i _

theorem sample_draw (F : Classes ℓ) (x : Graph n) :
    MeasurePreserving (draw F x) (coins n) (Path.Basis.atomLaw (probabilities F x)) := by
  refine ⟨draw_measurable F x,Measure.ext_of_singleton fun a => ?_⟩
  rw [Measure.map_apply (draw_measurable F x) (measurableSet_singleton _),
    Path.Basis.atomLaw_single (probabilities_nonneg _ _)]
  have hm : draw F x ⁻¹' {a} =
      Set.univ.pi (fun i => sample (row F x i) ⁻¹' {a i}) := by
    ext r
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_pi,Set.mem_univ,true_implies]
    exact funext_iff
  rw [hm,coins,Measure.pi_pi,probabilities,ENNReal.ofReal_prod_of_nonneg
    (fun i _ => row_nonneg F x i _)]
  exact prod_congr rfl fun i _ => sample_mass (row_nonneg F x i) (row_total F x i) _

end GraphClustering.GraphSample
end
