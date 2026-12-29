module

public import LikelihoodMeasure

/-! The shifted matrix law at a fixed angle and arbitrary extra tests. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}
variable {U V : Set (Vertex n ℓ)}
variable {F : Test n p ℓ} {c : ℝ≥0∞}


def conditional (P Q : Population ℓ) (F : Test n p ℓ) (g : Graph n) (a : Aux n ℓ)
    (x j : Draw n ℓ) (w v : E p) (z t : Loads n) :=
  ∫⁻ Y, F g a x j ((w,v),(z,t),Y + (signal P w x z + signal Q v j t))
    ∂stdGaussian (Data n p)

def AtAngle (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ)
    (F : Test n p ℓ) (y : ℝ) (c : ℝ≥0∞) :=
  ∀ g, Path.Upper g → ∀ a x j w v z t, Keep U H g a w x z → Keep V H g a v j t →
    scaled w v = y → conditional P Q F g a x j w v z t ≤ c

theorem unit_valid : Valid (1 : Test n p ℓ) := fun _ _ _ _ => measurable_one

theorem unit_angle (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H y : ℝ) :
    AtAngle P Q U V H (p := p) 1 y 1 := by
  intro g _ a x j w v z t _ _ _
  simp [conditional]

theorem mult_finite (P : Population ℓ) (g : Graph n) (x : Draw n ℓ) : graphMult P g x ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem integrated_eq (P Q : Population ℓ) (U V : Set (Vertex n ℓ)) (H : ℝ) (hF : Valid F)
    (g : Graph n) (a : Aux n ℓ) (x j : Draw n ℓ) (w v : E p) (z t : Loads n) :
    integrated P Q U V H F w v g a x z j t =
      if Keep U H g a w x z ∧ Keep V H g a v j t then
        graphMult P g x * graphMult Q g j *
          (ex (Pressure.interactionSum (Pressure.root z) (beta P Q n w v) (marks x) j t) *
            conditional P Q F g a x j w v z t)
      else 0 := by
  by_cases hw : Keep U H g a w x z
  · by_cases hv : Keep V H g a v j t
    · simp only [integrated,integrand,term,hw,hv,ite_true,and_self]
      simp_rw [mul_mul_mul_comm (graphMult P g x) _ (graphMult Q g j),mul_assoc
        (graphMult P g x * graphMult Q g j)]
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (mult_finite _ _ _) (mult_finite _ _ _)),
        Angular.kernel _ _ (f := fun Y => F g a x j ((w,v),(z,t),Y))
          ((hF g a x j).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))),
        inner_eq]
      rfl
    · simp [integrated,integrand,term,hv]
  · simp [integrated,integrand,term,hw]

structure Restricted [NeZero ℓ] (h : Range P δ T) (K : ℝ) (U : Set (Vertex n ℓ)) : Prop where
  measurable : MeasurableSet U
  good : ∀ r ∈ U, empirical h K r

theorem integrated_le [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (hF : Valid F) (hc : AtAngle P Q U V H F y c) (hw : scaled w v = y) :
    Reference.supported P Q δ (Reference.cap δ T) K (T+1) (beta P Q n w v) c
      (integrated P Q U V H F w v) := by
  intro g hg a x z j t
  rw [integrated_eq P Q U V H hF]
  split
  · rename_i ht
    have h₁ := s.rows.window h.left (hU.good _ ht.1.2)
    have h₂ := s.rows.window h.right (hV.good _ ht.2.2)
    rw [ite_eq_left ⟨h₁,h₂⟩]
    exact mul_le_mul_right (mul_le_mul_right (hc g hg a x j w v z t ht.1 ht.2 hw) _) _
  · exact zero_le

theorem massAt_zero (P Q : Population ℓ) (U V : Set (Vertex n ℓ))
    (F : Test n p ℓ) (hz : ¬ (Three.Radial H w ∧ Three.Radial H v)) :
    massAt P Q U V H F w v = 0 := by
  have he (g : Graph n) (a : Aux n ℓ) (x j : Draw n ℓ) (z t : Loads n) (Y : Data n p) :
      integrand P Q U V H F g a x j ((w,v),(z,t),Y) = 0 := by
    by_cases hw : Three.Radial H w
    · have hv : ¬ Three.Radial H v := fun hv => hz ⟨hw,hv⟩
      simp [integrand,term,Keep,hv]
    · simp [integrand,term,Keep,hw]
  simp [massAt,jointMean,graphMean,doubleMean,Pressure.postMean,integrated,he]

theorem massAt_bound [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hU : Restricted h.left K U) (hV : Restricted h.right K V)
    (hF : Valid F) (hc : AtAngle P Q U V H F y c) (hw : scaled w v = y) :
    massAt P Q U V H F w v ≤ ex (gain P Q δ T K b H n y) *
      (c * ENNReal.ofReal (uniformCost δ T K)) ∧
    (2*√p < ‖v‖ → massAt P Q U V H F w v = 0) := by
  by_cases hz : Three.Radial H w ∧ Three.Radial H v
  · refine ⟨?_,fun h' => False.elim ((hz.2.size s.radial.cols).not_gt h')⟩
    have hu := joint_bound (s.rows.ready h) (integrated_le s h hU hV hF hc hw)
    have hp := uniformCost_pos h.left.pos (zero_lt_one.trans_le h.left.big) K
    refine hu.trans ?_
    unfold uniformCost at hp
    rw [ENNReal.ofReal_mul hp.le,← mul_assoc,mul_comm (ex _),← hw]
    exact mul_le_mul_right (ex_mono (gain_bound s h hz.1 hz.2)) _
  · simp [massAt_zero P Q U V F hz]

end GraphClustering.Likelihood
end
