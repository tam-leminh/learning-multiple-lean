module

public import CubeGram

/-! Calibration as a smooth finite expression near an independent law. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube

variable {ℓ : ℕ}

def expect (P : Population ℓ) (v : Vec ℓ) : ℝ := ∑ i, P.π i * v i
def tilted (P : Population ℓ) (v : Vec ℓ) : ℝ := ∑ i, P.π i * P.a i * v i

theorem expect_const (P : Population ℓ) (r : ℝ) :
    expect P (fun _ => r) = r := by rw [expect, ← sum_mul, P.total, one_mul]

theorem tilted_const (P : Population ℓ) (r : ℝ) :
    tilted P (fun _ => r) = r := by rw [tilted, ← sum_mul, P.mean_a, one_mul]

variable [NeZero ℓ]

theorem avg_const (P : Population ℓ) (r : ℝ) (k : ℕ) :
    avg P.η (fun _ => r) k = r := by
  obtain ⟨_,_,hd,hη,_⟩ := P.common_box P
  rw [avg, ← sum_mul, posterior_sum hd hη, one_mul]

theorem vertex_one (P : Population ℓ) : vertex P (fun _ => 1) (fun _ => 1) = 1 := by
  obtain ⟨_,_,_,hη,_⟩ := P.common_box P
  apply (vertex_sum P (fun _ => 1) (fun _ => 1)).unique
  simp only [avg_const, mul_one]
  exact mass_hasSum hη

theorem edge_const (P : Population ℓ) (r : ℝ) (v : Vec ℓ) :
    edge P (fun _ => r) v = r * tilted P v := by
  obtain ⟨_,_,hd,hη,_⟩ := P.common_box P
  have h := (degree_q_hasSum hd hη (v,0,0)).div_const (mean P.η)
  have he : (∑ i, P.η.1 i * P.η.2 i * v i) / mean P.η = tilted P v := by
    rw [P.mean_eq, sum_div]
    refine sum_congr rfl fun i _ => ?_
    change P.π i * (P.D * P.a i) * v i / P.D = _
    have hp := P.degree_pos
    field_simp
  rw [he] at h
  refine (edge_sum P (fun _ => r) v).unique ((h.mul_left r).congr_fun fun k => ?_)
  rw [avg_const, sizeMass]
  ring

def factor (P : Population ℓ) (t : ℝ) : ℝ := P.D * t^2 / (1 - cg P.η * t^2)
def phiVal (P : Population ℓ) (e : Triple ℓ) : ℝ :=
  vertex P e.1 e.1 + factor P e.2.2 * edge P e.2.1 e.2.1 ^ 2

theorem phi_eq (P : Population ℓ) (e : Triple ℓ) :
    phiVal P e = rawProduct P.η e e := by
  rw [rawProduct, vertexProduct, endpointProduct, (vertex_sum P _ _).tsum_eq,
    (edge_sum P _ _).tsum_eq, P.mean_eq, phiVal, factor]
  ring

def rStar : ℝ := (1 + √2) / 3
def star (P : Population ℓ) : Triple ℓ := (fun _ => 1, fun _ => rStar, P.τ)
def strength (P : Population ℓ) (e : Triple ℓ) := (√(phiVal P e))⁻¹

theorem rStar_bounds : 1 / 2 < rStar ∧ rStar < 1 := by
  unfold rStar
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

omit [NeZero ℓ] in
theorem factor_pos (P : Population ℓ) (ht : P.τ ≠ 0) (hb : P.B < 1) :
    0 < factor P P.τ := by
  have hg : cg P.η * P.τ^2 = P.B := P.graph_level
  rw [factor,hg]
  exact div_pos (mul_pos P.degree_pos (sq_pos_of_ne_zero ht)) (sub_pos.mpr hb)

theorem star_value (P : Population ℓ) :
    phiVal P (star P) = 1 + factor P P.τ * (rStar^2)^2 := by
  simp only [phiVal, star, vertex_one, edge_const, tilted_const, sq]

theorem star_pos (P : Population ℓ) (ht : P.τ ≠ 0) (hb : P.B < 1) :
    0 < phiVal P (star P) := by
  rw [star_value]
  have hf := factor_pos P ht hb
  positivity

omit [NeZero ℓ] in
theorem smooth_strength (P : Population ℓ) (e : Triple ℓ)
    (h : cg P.η * e.2.2 ^ 2 < 1) (hp : 0 < phiVal P e) :
    ContDiffAt ℝ ∞ (strength P) e := by
  have hφ : ContDiffAt ℝ ∞ (phiVal P) e := by
    refine ContDiffAt.add (smooth_gram _ _ (by fun_prop) (by fun_prop)) ?_
    refine ContDiffAt.mul (ContDiffAt.div (by fun_prop) (by fun_prop) (sub_pos.mpr h).ne') ?_
    exact (smooth_gram P.η (sizeMass P.η) (u := fun a : Triple ℓ => a.2.1)
      (v := fun a : Triple ℓ => a.2.1) (by fun_prop) (by fun_prop)).pow 2
  exact (hφ.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

end GraphClustering.Cube
end
