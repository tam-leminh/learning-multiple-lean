module

public import ReplicateSpike
public import ReplicateGraphForms
public import ProbeGaussian
public import PropOneSignsProject

/-! An independent pair of noises from one observation and a fresh Gaussian seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood GraphClustering.Replicate
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {P : Population ℓ}
variable {x : Draw n ℓ} {z : Loads n} {w : E p} {g : Graph n} {u : Fin n → Fin ℓ}
variable {δ R b α C A B B₁ B₂ η D c s ν Λ d ε : ℝ}


abbrev Pair (n p : ℕ) := Angular.Data n p × Angular.Data n p

def splitNoise (a b : ℝ) (z : Pair n p) : Pair n p :=
  (a • z.1 + b • z.2, b • z.1 - a • z.2)

theorem split_meas (a b : ℝ) : Measurable (splitNoise (n := n) (p := p) a b) := by
  unfold splitNoise
  fun_prop

theorem split_sq {a b : ℝ} (h : a^2+b^2 = 1) (z : Pair n p) :
    ‖(splitNoise a b z).1‖^2 + ‖(splitNoise a b z).2‖^2 = ‖z.1‖^2 + ‖z.2‖^2 := by
  simp only [splitNoise,norm_add_sq_real,norm_sub_sq_real,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (‖z.1‖^2 + ‖z.2‖^2)*h

theorem split_addr {a b : ℝ} (s t : WithLp 2 (Pair n p)) :
    ⟪WithLp.toLp 2 (splitNoise a b s.ofLp),t⟫ =
      ⟪s,WithLp.toLp 2 (splitNoise a b t.ofLp)⟫ := by
  rw [WithLp.prod_inner_apply,WithLp.prod_inner_apply]
  simp only [splitNoise,inner_add_left,inner_sub_left,
    inner_add_right,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  ring

def twoNoise (n p : ℕ) := (stdGaussian (Angular.Data n p)).prod (stdGaussian (Angular.Data n p))

instance twoNoise_prob : IsProbabilityMeasure (twoNoise n p) := by unfold twoNoise; infer_instance

theorem split_preserving {a b : ℝ} (h : a^2+b^2 = 1) :
    MeasurePreserving (splitNoise a b) (twoNoise n p) (twoNoise n p) := by
  let f := fun z : WithLp 2 (Pair n p) => WithLp.toLp 2 (splitNoise a b z.ofLp)
  have hf : Measurable f :=
    (WithLp.measurable_toLp 2 _).comp ((split_meas a b).comp (WithLp.measurable_ofLp 2 _))
  let P := WithLp.toLp 2 (V := Pair n p)
  have hp : Measurable P := WithLp.measurable_toLp 2 _
  have he : ((twoNoise n p).map P).map f = (twoNoise n p).map P := by
    apply Measure.ext_of_charFun
    funext t
    rw [Probe.char_transpose _ _ hf t (f t) (fun z => split_addr z t)]
    unfold P twoNoise
    rw [charFun_prod,charFun_prod]
    simp only [charFun_stdGaussian,← Complex.exp_add,← Complex.ofReal_pow]
    congr 1
    have hc := congrArg Complex.ofReal (split_sq h t.ofLp)
    rw [Complex.ofReal_add,Complex.ofReal_add] at hc
    simp only [f]
    linear_combination (-1/2:ℂ)*hc
  refine ⟨split_meas a b,?_⟩
  have hi := congrArg (Measure.map (@WithLp.ofLp 2 (Pair n p))) he
  rw [Measure.map_map hf hp,Measure.map_map (WithLp.measurable_ofLp 2 _) (hf.comp hp),
    Measure.map_map (WithLp.measurable_ofLp 2 _) hp] at hi
  exact hi.trans Measure.map_id

theorem scaled_signal (P : Population ℓ) (x : Draw n ℓ) (z : Loads n) (w : E p)
    (hα : 0 ≤ α) :
    √α • signal P w x z = feature (α * P.ν) (signed x z) w := by
  rw [signal,feature,feature,smul_smul,← sqrt_mul hα,mul_left_comm]

theorem split_signal (P : Population ℓ) (x : Draw n ℓ) (z : Loads n) (w : E p)
    (hα : α ∈ Set.Icc (0:ℝ) 1) (e : Pair n p) :
    splitNoise (√α) (√(1-α)) (e.1 + signal P w x z,e.2) =
      (feature (α*P.ν) (signed x z) w + (splitNoise (√α) (√(1-α)) e).1,
      feature ((1-α)*P.ν) (signed x z) w + (splitNoise (√α) (√(1-α)) e).2) := by
  simp only [splitNoise,smul_add,scaled_signal P x z w hα.1,scaled_signal P x z w (sub_nonneg.mpr hα.2)]
  congr 1 <;> abel

theorem feature_operator (hν : 0 < ν) (hn : 0 < n) (hp : 0 < p)
    (x : Draw n ℓ) (z : Loads n) (w : E p) :
    matrix (feature ν (signed x z) w) =
      √(ν/√((n:ℝ)*p)) • InnerProductSpace.rankOne ℝ (signed x z) w := by
  ext u i
  rw [projected_feature ν x z w u hν hn hp i]
  change _ = (√(ν/√((n:ℝ)*p)) • ((InnerProductSpace.rankOne ℝ (signed x z) w) u)) i
  rw [InnerProductSpace.rankOne_apply]
  simp only [signed,PiLp.smul_apply,smul_eq_mul]
  ring

end GraphClustering.Recovery
end
