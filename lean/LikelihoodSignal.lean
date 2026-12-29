module

public import ReferenceLarge
public import ThreeMarginal

/-! The graph model's signed loadings, Gaussian matrix mean and two-direction coefficient. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Likelihood

variable {n p ℓ : ℕ} {δ T K H b y : ℝ} {P Q : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Fin n → Label ℓ} {z t : Fin n → ℝ}


abbrev Draw (n ℓ : ℕ) := Fin n → Label ℓ
abbrev Loads (n : ℕ) := Fin n → ℝ

def signed (x : Draw n ℓ) (z : Loads n) : E n :=
  WithLp.toLp 2 (fun i => PairCount.bit (x i).2 * √(z i))

def signal (P : Population ℓ) (w : E p) (x : Draw n ℓ) (z : Loads n) :=
  feature P.ν (signed x z) w

def beta (P Q : Population ℓ) (n : ℕ) (w v : E p) := coeff n P.ν Q.ν w v

theorem inner_eq (P Q : Population ℓ) (w v : E p) (x j : Draw n ℓ) (z t : Loads n) :
    ⟪signal P w x z,signal Q v j t⟫ =
      Pressure.interactionSum (Pressure.root z) (beta P Q n w v) (marks x) j t := by
  rw [signal,signal,pair_feature,PiLp.inner_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [signed,WithLp.ofLp_toLp,Real.inner_apply,beta,Pressure.root,PairCount.spin,marks]
  ring

theorem msignal {Ω : Type} [MeasurableSpace Ω] (P : Population ℓ) (x : Draw n ℓ)
    {u : Ω → E p} {Z : Ω → Loads n} (hu : Measurable u) (hz : Measurable Z) :
    Measurable fun r => signal P (u r) x (Z r) := by
  have hc : Continuous (signed x) := by unfold signed; fun_prop
  exact mfeature (hc.measurable.comp hz) hu _

structure Size (δ T K b H : ℝ) (n p : ℕ) : Prop where
  rows : Large δ T K n
  radial : Three.Sizing n p b H

def inflation (P Q : Population ℓ) (K : ℝ) (n : ℕ) :=
  P.ν*Q.ν * Pressure.height (P.τ*Q.τ) (tangent P Q) * (9*K) / √n

def contribution (P Q : Population ℓ) := P.ν * Q.ν * prodS P Q / 2

theorem rescale (P Q : Population ℓ) (hn : 0 < n) (K : ℝ) (w v : E p) :
    Reference.exponent n (prodS P Q) (P.τ*Q.τ) (tangent P Q) K (beta P Q n w v) =
    ‖Three.U w‖^2 * ‖Three.U v‖^2 * (contribution P Q + inflation P Q K n) * scaled w v ^ 2 := by
  let c := beta P Q n w v
  let D := Pressure.height (P.τ*Q.τ) (tangent P Q)
  have he : n*c^2 = P.ν*Q.ν * ‖Three.U w‖^2 * ‖Three.U v‖^2 * scaled w v ^ 2 :=
    coeff_sq w v P.strength.le Q.strength.le hn
  have hh : (n:ℝ) / √n = √n := by
    rw [div_eq_iff (by positivity),← sq,sq_sqrt (by positivity)]
  calc
    _ = ((n:ℝ)*c^2)*(prodS P Q/2+D*(9*K)/√n) := by
      rw [Reference.exponent]
      unfold c D
      conv_lhs => rw [← hh]
      ring
    _ = _ := by rw [he,contribution,inflation]; unfold D; ring

theorem contribution_range [NeZero ℓ] (h : Partners P Q δ T) :
    0 ≤ contribution P Q ∧ contribution P Q ≤ 1 := by
  constructor
  · exact div_nonneg (mul_nonneg (mul_pos P.strength Q.strength).le h.prodS_nonneg)
      (by norm_num)
  · rw [contribution,h.product_id,div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
    exact (mul_le_of_le_one_right h.left.level_pos.le
      (sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num)))).trans h.left.signal

theorem separation [NeZero ℓ] (h : Partners P Q δ T) :
    contribution P Q ≤ level P/2 - δ/4 * gap P Q ^ 2 := by
  rw [contribution,h.product_id]
  rcases h.separated with h' | h'
  · subst Q
    rw [gap_self]
    simp
  · linarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (gap P Q))]

def penalty (δ T K : ℝ) := 2*heightMax δ T * (9*K)
def slack (δ T K b H : ℝ) := 3*(b*H)+4*penalty δ T K

theorem inflation_le [NeZero ℓ] (h : Partners P Q δ T) (hk : 0 < K) (n : ℕ) :
    inflation P Q K n ≤ penalty δ T K / √n := by
  have hp := heightMax_pos h.left.pos (zero_lt_one.trans_le h.left.big)
  have hx := Pressure.height_pos h.sign h.tangent_pos
  unfold inflation penalty
  gcongr
  · exact h.strength_le
  · exact h.height_upper

def gain (P Q : Population ℓ) (δ T K b H : ℝ) (n : ℕ) (y : ℝ) :=
  (level P/2 - δ/4 * gap P Q ^ 2 + slack δ T K b H / √n)*y^2

theorem gain_bound [NeZero ℓ] (s : Size δ T K b H n p) (h : Partners P Q δ T)
    (hw : Three.Radial H w) (hv : Three.Radial H v) :
    Reference.exponent n (prodS P Q) (P.τ*Q.τ) (tangent P Q) K (beta P Q n w v) ≤
      gain P Q δ T K b H n (scaled w v) := by
  have u := s.radial
  have hb := u.big
  have hH := u.pos
  have hk := s.rows.positive
  have hm := heightMax_pos h.left.pos (zero_lt_one.trans_le h.left.big)
  have hp : 0 ≤ penalty δ T K := by unfold penalty; positivity
  have ht : contribution P Q + inflation P Q K n - contribution P Q ≤ penalty δ T K / √n :=
    by rw [add_sub_cancel_left]; exact inflation_le h hk n
  have ha := hw.compare u.hn u.hp hb u.aspect hH.le
  have hd := hv.compare u.hn u.hp hb u.aspect hH.le
  have hu := Three.radial_factor (sq_nonneg _) (hw.two u.hp u.cols)
    (sq_nonneg _) (hv.two u.hp u.cols) (abs_le.mp ha).2 (abs_le.mp hd).2
    (by positivity) (contribution_range h).1 (contribution_range h).2 ht (by positivity)
  rw [rescale P Q u.hn,gain]
  refine mul_le_mul_of_nonneg_right (hu.trans ?_) (sq_nonneg _)
  exact add_le_add (separation h) (le_of_eq (by unfold slack; ring))

end GraphClustering.Likelihood
end
