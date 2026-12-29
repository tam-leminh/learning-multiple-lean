module

public import ThreeKeep

/-! Simultaneous quadratic form and trace bounds for all partner laws. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}
variable (r : Rows n) (θ ϕ : Law)
variable {K : ℝ} {z : E n} {w : E p}


theorem weighted_error {x : E n} (hx : Typical r θ K x)
    (a : Triple) (ha : ∀ k, |a k| ≤ 2) :
    |(∑ i, a (r.loc i)*x i^2) - n*dot a θ.q| ≤ 12*K*√n := by
  have he : (∑ i, a (r.loc i)*x i^2) - n*dot a θ.q =
      ∑ k, a k * blockError r θ x k := by
    rw [show n*dot a θ.q = ∑ i, a (r.loc i)*θ.q (r.loc i) from
      (r.average (fun k => a k * θ.q k)).symm,← sum_sub_distrib,r.split]
    refine sum_congr rfl fun k _ => ?_
    rw [blockError,mul_sub,mul_sum,sum_sub_distrib]
    have h (i : Fin n) (hi : i ∈ r.part k) : r.loc i = k := (mem_filter.mp hi).2
    congr 1
    · exact sum_congr rfl fun i hi => by rw [h i hi]
    · rw [mul_left_comm,← mul_assoc,mul_comm _ ((r.part k).card:ℝ),← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun i hi => by rw [h i hi,mul_comm]
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : GroupIndex, 2 * (2*K*√n) := by
      refine sum_le_sum fun k _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha k) (hx k) (abs_nonneg _) (by norm_num)
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]; push_cast; ring

theorem x_size (hn : 0 < n) (hk : K ≤ √n)
    (hz : Typical r θ K (scaleRows r θ z)) : ‖X r θ z‖ ≤ 4 := by
  have hh := (abs_le.mp (weighted_error r θ hz (fun _ => 1) (by intro k; norm_num))).2
  simp only [dot,one_mul,θ.mean,div_self (by norm_num : (3:ℝ) ≠ 0),mul_one] at hh
  apply le_of_sq_le_sq _ (by norm_num)
  rw [X,scaled_sq,div_le_iff₀ (by positivity),EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ n by positivity),sqrt_nonneg (n:ℝ)]

theorem dot_signal (hn : 0 < n) (hz : Typical r θ K (scaleRows r θ z)) :
    |θ.ν*⟪X r θ z,H r ϕ (X r θ z)⟫ - dot θ.f ϕ.f| ≤ 12*K/√n := by
  have hn' : (0:ℝ) < n := by positivity
  have hh (k : GroupIndex) : |θ.ν * ϕ.f k| ≤ 2 := by
    rw [abs_of_nonneg (mul_nonneg θ.positive.le (ϕ.range _).1)]
    exact (mul_le_of_le_one_left (ϕ.range _).1 θ.strength).trans (ϕ.range _).2
  have he : dot (fun k => θ.ν * ϕ.f k) θ.q = dot θ.f ϕ.f := by
    unfold dot
    congr 1
    exact sum_congr rfl fun k _ => by unfold Law.f; ring
  have hx : n*(θ.ν*⟪X r θ z,H r ϕ (X r θ z)⟫) =
      ∑ i, θ.ν * ϕ.f (r.loc i) * scaleRows r θ z i ^ 2 := by
    rw [mul_left_comm,← signal_cross,scale_cross,mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold Law.f; ring
  apply le_of_mul_le_mul_left _ hn'
  rw [← abs_of_pos hn',← abs_mul,mul_sub,hx,abs_of_pos hn',← he]
  refine (weighted_error r θ hz _ hh).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt hn'.le]

def FormBounds (K : ℝ) (z : E n) :=
  ∀ ϕ : Law,
    ‖X r θ z‖ + ‖H r ϕ (X r θ z)‖ + ‖((H r ϕ)^2) (X r θ z)‖ + tr ((H r ϕ)^4)/n ≤ 44 ∧
    |θ.ν*⟪X r θ z,H r ϕ (X r θ z)⟫ - dot θ.f ϕ.f| ≤ 12*K/√n

theorem form_bounds (hn : 0 < n) (hk : K ≤ √n)
    (hz : Typical r θ K (scaleRows r θ z)) : FormBounds r θ K z := by
  intro ψ
  refine ⟨?_,dot_signal r θ ψ hn hz⟩
  have hf := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (fourth_bound r ψ)
  rw [square_eval]
  linarith [x_size r θ hn hk hz,weight_size r ψ (X r θ z),
    weight_size r ψ (H r ψ (X r θ z))]

theorem Radial.compare {b : ℝ} (hw : Radial K w) (hn : 0 < n) (hp : 0 < p)
    (hb : 1 ≤ b) (ha : (n:ℝ) ≤ b*p) (hk : 0 ≤ K) :
    |‖U w‖^2-1| ≤ b*K/√n := by
  refine (hw.sq hp).trans ?_
  have ht : 0 < b := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm b,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact ha.trans (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity))

end GraphClustering.Three
end
