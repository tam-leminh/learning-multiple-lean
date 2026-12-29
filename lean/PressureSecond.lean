module

public import PressurePosterior

/-! Integrate the independent signs, types and loadings of the second draw. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.Degree GraphClustering.PairTest
open scoped ENNReal
variable {ℓ n : ℕ} {δ R : ℝ} {η : Param ℓ} {P : Population ℓ}
variable {d : Fin n → ℕ} {v : Fin n → ℝ}


def baseWeight (η : Param ℓ) (k : ℕ) (j : Label ℓ) := posterior η k j.1/2

def postWeight (η : Param ℓ) (d : Fin n → ℕ) (y : Fin n → Label ℓ) :=
  ∏ i, baseWeight η (d i) (y i)

def mono (k : ℕ) (x b z : ℝ) (s : Bool) (j : Label ℓ) (t : ℝ) :=
  factor x (s,j.2)^k * exp (b*z*√t*spin (s,j.2))

theorem mono_nonneg (k : ℕ) (hx : |x| ≤ 1) (b z : ℝ) (s : Bool) (j : Label ℓ) (t : ℝ) :
    0 ≤ mono k x b z s j t := by
  have h : 0 ≤ factor x (s,j.2) := by
    rw [factor]
    have hh : |x*spin (s,j.2)| ≤ 1 := by simpa only [abs_mul,abs_spin,mul_one] using hx
    linarith [(abs_le.mp hh).1]
  unfold mono
  positivity

theorem mono_integrable (P : Population ℓ) (k : ℕ) (x b z : ℝ) (s : Bool) (j : Label ℓ) :
    Integrable (mono k x b z s j) (P.b j.1) := by
  exact mark_integrable P j.1
    (f := fun y => factor x (s,j.2)^k * exp (b*z*y*spin (s,j.2))) (by fun_prop)

theorem mono_average (k : ℕ) (x b z : ℝ) (s : Bool) (j : Fin ℓ) (t : ℝ) :
    (mono k x b z s (j,true) t + mono k x b z s (j,false) t)/2 =
    signed k x b z (√t) := by
  cases s <;> simp [mono,spin,bit,factor,signed,sub_eq_add_neg,add_comm]

theorem base_nonneg [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (k : ℕ) (j : Label ℓ) : 0 ≤ baseWeight η k j :=
  div_nonneg (posterior_pos hδ hη k j.1).le (by norm_num)

theorem post_nonneg [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (d : Fin n → ℕ) (y : Fin n → Label ℓ) : 0 ≤ postWeight η d y :=
  prod_nonneg fun _ _ => base_nonneg hδ hη _ _

theorem post_sum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (d : Fin n → ℕ) : ∑ y, postWeight η d y = 1 := by
  rw [show (∑ y, postWeight η d y) = ∏ i, ∑ j, baseWeight η (d i) j from
    (Fintype.prod_sum (κ := fun _ => Label ℓ) (fun i => baseWeight η (d i))).symm]
  refine prod_eq_one fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Eq.trans ?_ (posterior_sum hδ hη (d i))
  exact sum_congr rfl fun a _ => by rw [Fintype.sum_bool]; unfold baseWeight; dsimp; ring

theorem site_integral [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (k : ℕ) (x b z : ℝ) (s : Bool) :
    ∑ j : Label ℓ, baseWeight P.η k j * (∫ y, mono k x b z s j y ∂P.b j.1) =
      site (given P k) k x b z := by
  rw [Fintype.sum_prod_type,site,integral_given hδ hη k (by unfold signed; fun_prop)]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_bool,baseWeight,← mono_average k x b z s i]
  rw [integral_div,integral_add (mono_integrable P k x b z s (i,true))
    (mono_integrable P k x b z s (i,false))]
  ring

def monoProd (d : Fin n → ℕ) (v : Fin n → ℝ) (x b : ℝ)
    (s : Fin n → Bool) (y : Fin n → Label ℓ) (t : Fin n → ℝ) :=
  ∏ i, mono (d i) x b (v i) (s i) (y i) (t i)

theorem monoProd_integrable (P : Population ℓ) (d : Fin n → ℕ) (v : Fin n → ℝ)
    (x b : ℝ) (s : Fin n → Bool) (y : Fin n → Label ℓ) :
    Integrable (monoProd d v x b s y) (loadingLaw P.b y) :=
  Integrable.fintype_prod (fun i => mono_integrable P (d i) x b (v i) (s i) (y i))

theorem prod_integral [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (d : Fin n → ℕ) (v : Fin n → ℝ) (x b : ℝ) (s : Fin n → Bool) :
    ∑ y, postWeight P.η d y *
      (∫ t, monoProd d v x b s y t ∂loadingLaw P.b y) =
        ∏ i, site (given P (d i)) (d i) x b (v i) := by
  rw [show (∏ i, site (given P (d i)) (d i) x b (v i)) =
    ∏ i, ∑ j : Label ℓ, baseWeight P.η (d i) j *
      (∫ t, mono (d i) x b (v i) (s i) j t ∂P.b j.1) from
      prod_congr rfl fun i _ => (site_integral hδ hη _ _ _ _ (s i)).symm,
    Fintype.prod_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [postWeight,prod_mul_distrib,loadingLaw]
  congr 1
  exact integral_fintype_prod_eq_prod (fun i => mono (d i) x b (v i) (s i) (y i))

def postMean (P : Population ℓ) (d : Fin n → ℕ)
    (F : (Fin n → Label ℓ) → (Fin n → ℝ) → ℝ≥0∞) :=
  ∑ y, ENNReal.ofReal (postWeight P.η d y) * ∫⁻ t, F y t ∂loadingLaw P.b y

theorem monoProd_nonneg (d : Fin n → ℕ) (v : Fin n → ℝ) (hx : |x| ≤ 1)
    (b : ℝ) (s : Fin n → Bool) (y : Fin n → Label ℓ) (t : Fin n → ℝ) :
    0 ≤ monoProd d v x b s y t :=
  prod_nonneg fun _ _ => mono_nonneg _ hx _ _ _ _ _

theorem postMean_prod [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R P.η)
    (d : Fin n → ℕ) (v : Fin n → ℝ) (hx : |x| ≤ 1) (b : ℝ) (s : Fin n → Bool) :
    postMean P d (fun y t => ENNReal.ofReal (monoProd d v x b s y t)) =
      ENNReal.ofReal (∏ i, site (given P (d i)) (d i) x b (v i)) := by
  have h₀ := monoProd_nonneg d v hx b s (ℓ := ℓ)
  rw [postMean,← prod_integral hδ hη _ _ _ _ s,ENNReal.ofReal_sum_of_nonneg]
  · refine sum_congr rfl fun y _ => ?_
    rw [ENNReal.ofReal_mul (post_nonneg hδ hη _ _),
      ofReal_integral_eq_lintegral_ofReal (monoProd_integrable P _ _ _ _ _ _)
        (Eventually.of_forall (h₀ y))]
  · intro y _
    exact mul_nonneg (post_nonneg hδ hη _ _) (integral_nonneg (h₀ y))

end GraphClustering.Pressure
end
