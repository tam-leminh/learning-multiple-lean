module

public import LikelihoodKernel

/-! Original pressure argument for the angular likelihood. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood.Original

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}



open GraphClustering.Pressure GraphClustering.PairCount

def PostCap (P Q : Population ℓ) (U : Set (Vertex n ℓ)) (δ K B : ℝ) (D : ℝ≥0∞) :=
  ∀ u ∈ U, Even (size (Empirical.deg u)) →
    postMean Q (Empirical.deg u) (retained P.η Q (Empirical.deg u) (9*(K*√n)) (K/√δ)
      (marks u.1.1) (pairs (Empirical.deg u)) P.τ B (root u.2)) ≤ D

theorem mass_bound [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (hF : Valid F) (hc : AtAngle P Q U V H F y c) (hw : scaled w v = y)
    {D : ℝ≥0∞} (hd : PostCap P Q U δ K (beta P Q n w v) D) (hp : 0 < D) :
    massAt P Q U V H F w v ≤
      (c * ENNReal.ofReal (ratioCost δ (cap δ T) K (T+1))^2) * D := by
  have hr := s.rows.ready h
  have hf := integrated_le s h hU hV hF hc hw
  by_cases ht : c = ⊤
  · have ha : 0 < ENNReal.ofReal (ratioCost δ (cap δ T) K (T+1)) :=
      ENNReal.ofReal_pos.mpr (exp_pos _)
    rw [ht,ENNReal.top_mul (pow_ne_zero _ ha.ne'),ENNReal.top_mul hp.ne']
    exact le_top
  apply jointMean_le
  intro d he x z
  by_cases hw' : ∃ u ∈ U, Empirical.deg u = d ∧ u.1.1 = x ∧ u.2 = z
  · obtain ⟨u,hu,rfl,rfl,rfl⟩ := hw'
    have ha : c * ENNReal.ofReal (ratioCost δ (cap δ T) K (T+1))^2 ≠ ⊤ :=
      ENNReal.mul_ne_top ht (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    exact (post_ratio ha (weighted_restrict hr hf _ _ _)).trans
      (mul_le_mul_right (hd u hu he) _)
  · apply post_bound Q d
    intro j t
    refine le_trans (weighted_le hr.toPairParams d _ (u := 0) ?_) (by simp)
    intro g hg hgd a
    rw [integrated_eq P Q U V H hF,ite_eq_right (fun hh => hw' ⟨((x,g,a),z),hh.1.2,hgd,rfl,rfl⟩)]
    exact zero_le

end GraphClustering.Likelihood.Original
end
