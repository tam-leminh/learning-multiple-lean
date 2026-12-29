module

public import PressureCurve
public import ProfilePositive

/-! Averaging the quadratic bound under the common mixed Poisson law. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open GraphClustering.Degree
variable {ℓ : ℕ} [NeZero ℓ] {η : Param ℓ} {e e' : Triple ℓ} {δ R τ B : ℝ}


def crossR (η : Param ℓ) (e e' : Triple ℓ) (k : ℕ) :=
  Degree.avg η e.2.1 k * Degree.avg η e'.2.1 k

def crossQ (η : Param ℓ) (e e' : Triple ℓ) (k : ℕ) :=
  Degree.avg η e.1 k * Degree.avg η e'.1 k

def slope (η : Param ℓ) (e e' : Triple ℓ) (ρ : ℝ) :=
  (1/ρ - cg η)/endpointProduct η e e'

def loss (η : Param ℓ) (e e' : Triple ℓ) (A : ℝ) :=
  mean η * endpointProduct η e e' / (8*A)

omit [NeZero ℓ] in
theorem slope_pos (hr : 0 < ρ) (h : cg η * ρ < 1)
    (hj : 0 < endpointProduct η e e') : 0 < slope η e e' ρ :=
  div_pos (sub_pos.mpr ((lt_div_iff₀ hr).mpr h)) hj

theorem endpoint_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e') :
    HasSum (fun k => mass η k * k * crossR η e e' k)
      (mean η * endpointProduct η e e') := by
  have hv := ((endpointProduct_bounds hδ hη he he').1.mul_left (mean η))
  refine hv.congr_fun fun k => ?_
  rw [sizeMass,← mul_assoc (mean η),mul_div_cancel₀ _ (mean_pos hδ hη).ne',mul_comm (k:ℝ)]
  rfl

theorem upper_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hj : 0 < endpointProduct η e e') (hs : A = slope η e e' ρ) (x b : ℝ) :
    HasSum (fun k => mass η k * upper ρ (crossR η e e' k) A k x b)
      (mean η * endpointProduct η e e' * (b^2/(2*A) - (b-A*x)^2/(8*A))) := by
  have ht := endpoint_sum hδ hη he he'
  have h₁ := (((mass_second_hasSum hδ hη).sub ((mass_first_hasSum η).mul_right
    (1+1/ρ))).add (ht.mul_right A)).mul_right (u ρ x)
  have ha : mean η*(1+cg η)-mean η*(1+1/ρ)+mean η*endpointProduct η e e'*A = 0 := by
    rw [hs,slope,mul_assoc (mean η),mul_div_cancel₀ _ hj.ne']
    ring
  rw [ha,zero_mul] at h₁
  have h₂ := h₁.add (ht.mul_right (b^2/(2*A) - (b-A*x)^2/(8*A)))
  rw [zero_add] at h₂
  refine h₂.congr_fun fun k => ?_
  unfold upper
  ring

def major (η : Param ℓ) (e e' : Triple ℓ) (ρ A x b γ : ℝ) (k : ℕ) :=
  upper ρ (crossR η e e' k) A k x b +
    b^2*crossQ η e e' k/2 - γ*(Degree.avg η e.1 k-1)

theorem q_sum (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e) :
    HasSum (fun k => mass η k * Degree.avg η e.1 k) 1 := by
  have ht := hasSum_sum (s := univ) (fun i _ =>
    ((phi_hasSum (η.2 i)).mul_left (η.1 i)).mul_right (e.1 i))
  simp only [mul_one,he.total] at ht
  exact ht.congr_fun (fun k => mass_mul_avg hδ hη _ k)

omit [NeZero ℓ] in
theorem slope_ratio (hr : 0 < ρ) (hc : cg η*ρ < 1) (hj : 0 < endpointProduct η e e')
    (hs : A = slope η e e' ρ) :
    mean η * endpointProduct η e e' / A =
      mean η * ρ * endpointProduct η e e'^2 / (1-cg η*ρ) := by
  have hA := slope_pos hr hc hj
  have ht : 0 < 1-cg η*ρ := sub_pos.mpr hc
  rw [hs,div_eq_div_iff hA.ne' ht.ne',slope]
  field_simp

theorem major_sum (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (he' : Admissible η τ B e')
    (hr : 0 < ρ) (hc : cg η*ρ < 1) (hj : 0 < endpointProduct η e e')
    (ht : e.2.2*e'.2.2 = ρ) (hs : A = slope η e e' ρ) (x b γ : ℝ) :
    HasSum (fun k => mass η k * major η e e' ρ A x b γ k)
      (rawProduct η e e'*b^2/2 - loss η e e' A*(b-A*x)^2) := by
  have hv := (vertexProduct_bounds hδ hη he he').1
  have hu := upper_sum hδ hη he he' hj hs x b
  have hq := ((q_sum hδ hη he).sub (mass_hasSum hη)).mul_right γ
  have hh := (hu.add (hv.mul_right (b^2/2))).sub hq
  rw [sub_self,zero_mul,sub_zero] at hh
  rw [rawProduct,ht,← slope_ratio hr hc hj hs,loss]
  convert hh.congr_fun (g := fun k => mass η k * major η e e' ρ A x b γ k) (fun k => ?_) using 1
  · ring
  · unfold major crossQ
    ring

end GraphClustering.Pressure
end
