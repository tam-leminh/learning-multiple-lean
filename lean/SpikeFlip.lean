module

public import SpikeResolvent
public import SpikeProjected

/-! Orthogonal reflection of one row in any prescribed orthonormal basis. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real InnerProductSpace ContinuousLinearMap
open scoped RealInnerProductSpace
namespace GraphClustering.Spike

open Probe

variable {n p : ℕ} {X : Rect n p} {r t : ℝ} {b c v : E n} {q : E p}

def flip (z : E n) (G : Rect n p) : Rect n p :=
  G - (2 : ℝ) • rankOne ℝ z (adjoint G z)

def sgn (i j : Fin n) : ℝ := if i = j then -1 else 1

variable {z : E n}

theorem flip_cont (z : E n) : Continuous (flip (p := p) z) := by
  have ha : Continuous (fun G : Rect n p => adjoint G z) :=
    adjoint.continuous.clm_apply continuous_const
  have hb : Continuous (fun G : Rect n p => rankOne ℝ z (adjoint G z)) :=
    (rankOne ℝ z).continuous.comp ha
  exact continuous_id.sub ((continuous_const (y := (2:ℝ))).smul hb)

private def piece (z : E n) (x : V (Fin n × Fin p)) := outer z (adjoint (matrix x) z)

private theorem piece_inner (z : E n) (x y : V (Fin n × Fin p)) :
    ⟪x,piece z y⟫ = ⟪adjoint (matrix x) z,adjoint (matrix y) z⟫ := by
  rw [piece, ← matrix_pair, ← adjoint_inner_right (matrix x), real_inner_comm]

private def reflected (z : E n) (x : V (Fin n × Fin p)) := x - (2:ℝ) • piece z x

private theorem reflected_pair (z : E n) (x y : V (Fin n × Fin p)) :
    ⟪reflected z x,y⟫ = ⟪x,reflected z y⟫ := by
  rw [reflected,reflected,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_comm y (piece z x),
    piece_inner, piece_inner, real_inner_comm (adjoint (matrix x) z)]

private theorem reflected_norm (hz : ‖z‖ = 1) (x : V (Fin n × Fin p)) :
    ‖reflected z x‖ = ‖x‖ := by
  have hh : ‖piece z x‖^2 = ‖adjoint (matrix x) z‖^2 := by
    rw [← real_inner_self_eq_norm_sq, piece, outer_pair,
      real_inner_self_eq_norm_sq, hz, one_pow, one_mul, real_inner_self_eq_norm_sq]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [reflected,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,
    real_inner_smul_right,piece_inner,real_inner_self_eq_norm_sq,hh]
  ring

private theorem reflected_cont (z : E n) : Continuous (reflected (p := p) z) := by
  have hm : Continuous (fun x : V (Fin n × Fin p) => adjoint (matrix x) z) :=
    (adjoint.continuous.comp matrix_continuous).clm_apply continuous_const
  have hp : Continuous (piece (p := p) z) := outer_continuous.comp (continuous_const.prodMk hm)
  exact continuous_id.sub ((continuous_const (y := (2:ℝ))).smul hp)

private theorem flip_matrix (z : E n) (x : V (Fin n × Fin p)) :
    flip z (matrix x) = matrix (reflected z x) := by
  rw [reflected,flip,two_smul ℝ,two_smul ℝ,← sub_sub,← sub_sub,
    matrix_sub,matrix_sub,piece,matrix_outer]

/-- A fixed row reflection preserves the law of a matrix with independent
standard normal entries, also in a basis different from the coordinate basis. -/
theorem flip_law (hz : ‖z‖ = 1) :
    (noise (Fin n) (Fin p)).map (flip z) = noise (Fin n) (Fin p) := by
  have hm := (reflected_cont (p := p) z).measurable
  have he : (stdGaussian (V (Fin n × Fin p))).map (reflected z) =
      stdGaussian (V (Fin n × Fin p)) := by
    apply Measure.ext_of_charFun
    funext y
    rw [char_transpose _ _ hm y (reflected z y) (fun x => reflected_pair z x y),
      charFun_stdGaussian, charFun_stdGaussian, reflected_norm hz]
  rw [noise, Measure.map_map (flip_cont z).measurable matrix_continuous.measurable]
  have hh : flip (p := p) z ∘ matrix = matrix ∘ reflected (p := p) z :=
    funext (flip_matrix z)
  rw [hh, ← Measure.map_map matrix_continuous.measurable hm, he]

private def mirror (z : E n) : Op n := 1 - (2:ℝ) • rankOne ℝ z z

private theorem mirror_apply (z x : E n) :
    mirror z x = x - (2:ℝ) • ⟪z,x⟫ • z := by
  rw [mirror,sub_apply,one_eval,smul_apply,rankOne_apply]

private theorem mirror_sym (z : E n) : Sym (mirror z) := by
  intro x y
  change ⟪mirror z x,y⟫ = ⟪x,mirror z y⟫
  rw [mirror_apply,mirror_apply,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_comm z x]
  ring

private theorem mirror_twice (hz : ‖z‖ = 1) (x : E n) : mirror z (mirror z x) = x := by
  have hh : ⟪z,mirror z x⟫ = -⟪z,x⟫ := by
    rw [mirror_apply,inner_sub_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hz]
    ring
  rw [mirror_apply,hh,neg_smul,smul_neg,sub_neg_eq_add,mirror_apply,sub_add_cancel]

private theorem mirror_norm (hz : ‖z‖ = 1) (x : E n) : ‖mirror z x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,sym_inner (mirror_sym z),mirror_twice hz,
    real_inner_self_eq_norm_sq]

private theorem flip_apply (z : E n) (G : Rect n p) (x : E p) :
    flip z G x = mirror z (G x) := by
  rw [mirror_apply, flip, sub_apply, smul_apply, rankOne_apply,adjoint_inner_left]

theorem flip_norm (hz : ‖z‖ = 1) (G : Rect n p) : ‖flip z G‖ = ‖G‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    rw [flip_apply,mirror_norm hz]
    exact G.le_opNorm x
  · refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
    have h := (flip z G).le_opNorm x
    rwa [flip_apply,mirror_norm hz] at h

private theorem flip_adjoint (z : E n) (G : Rect n p) (x : E n) :
    adjoint (flip z G) x = adjoint G (mirror z x) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,adjoint_inner_left,flip_apply,sym_inner (mirror_sym z)]

private theorem mirror_basis (b : OrthonormalBasis (Fin n) ℝ (E n)) (i j : Fin n) :
    mirror (b i) (b j) = sgn i j • b j := by
  rw [mirror_apply,sgn]
  by_cases h : i = j
  · subst j
    rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,one_smul,
      two_smul ℝ,← sub_sub,sub_self,zero_sub,ite_eq_left rfl,neg_one_smul]
  · rw [b.orthonormal.inner_eq_zero h,zero_smul,smul_zero,sub_zero,ite_eq_right h,one_smul]

private theorem left_mirror (hz : ‖z‖ = 1) (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) (x : E n) :
    left (flip z X) t (mirror z x) = mirror z (left X t x) := by
  have hu : ‖flip z X‖^2 ≤ t-r := by rwa [flip_norm hz]
  have hh := left_cancel hr hu (mirror z (left X t x))
  rw [flip_adjoint,mirror_twice hz,flip_apply,← map_smul,← map_sub,left_apply hr hX] at hh
  exact hh

theorem flip_left (b : OrthonormalBasis (Fin n) ℝ (E n)) (i j k : Fin n)
    {t r : ℝ} {X : Rect n p} (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) :
    ⟪b j,left (flip (b i) X) t (b k)⟫ = sgn i j * sgn i k * ⟪b j,left X t (b k)⟫ := by
  have hz := b.orthonormal.norm_eq_one i
  have hh := left_mirror hz hr hX (mirror (b i) (b k))
  rw [mirror_twice hz] at hh
  rw [hh, ← sym_inner (mirror_sym (b i)), mirror_basis, mirror_basis, map_smul,
    real_inner_smul_left, real_inner_smul_right, mul_assoc]

private theorem mirror_J (d : Spectrum n) (s : ℝ) (i : Fin n) (x : E n) :
    d.J s (mirror (d.b i) x) = mirror (d.b i) (d.J s x) := by
  rw [mirror_apply,mirror_apply,map_sub,map_smul,map_smul,d.diag_J s,
    ← sym_inner (d.diag_J s).sym,d.diag_J s,real_inner_smul_left,← smul_smul,
    smul_comm ⟪d.b i,x⟫]

theorem flip_projected (d : Spectrum n) (s : ℝ) (q : E p) (G : Rect n p) (i : Fin n) :
    d.projected s q (flip (d.b i) G) = flip (d.b i) (d.projected s q G) := by
  ext1 y
  rw [flip_apply]
  simp only [Spectrum.projected,Spectrum.weighted,smul_apply,comp_apply,sub_apply,
    rankOne_apply,flip_apply]
  rw [← map_smul (mirror (d.b i)), ← map_sub (mirror (d.b i)), mirror_J,
    map_smul (mirror (d.b i))]

end GraphClustering.Spike
end
