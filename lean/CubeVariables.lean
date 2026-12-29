module

public import CubeCalibrate

/-! Free coordinates for any subset of the three supplied parameters. The first
index records covariance, the last group records increments in unknown values. -/

@[expose] public section
noncomputable section
open Finset MeasureTheory Filter Real GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ContDiff Classical
namespace GraphClustering.Cube


/-- Known interaction, feature strength and root moment, in that order. -/
abbrev Given := Fin 3 → Bool
def unknown (g : Given) := (univ.filter fun a => g a = false).card
def dimension (ℓ : ℕ) (g : Given) := 2*ℓ - 3 + unknown g

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given}

def middle (i j : Fin ℓ) := (univ.erase i).erase j

abbrev Index (i j : Fin ℓ) (g : Given) :=
  Unit ⊕ (Bool × ↥(middle i j)) ⊕ ↥(univ.filter fun a => g a = false)
abbrev Point (i j : Fin ℓ) (g : Given) := Index i j g → ℝ
abbrev first : Index i j g := Sum.inl ()

theorem index_card (hij : i < j) (g : Given) :
    Fintype.card (Index i j g) = dimension ℓ g := by
  have h : j ∈ univ.erase i := mem_erase.mpr ⟨hij.ne',mem_univ _⟩
  unfold Index
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
  rw [Fintype.card_unit, Fintype.card_bool, Fintype.card_coe, Fintype.card_coe,
    middle, card_erase_of_mem h, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
    dimension, unknown]
  omega

def delta (x : Point i j g) (k : Fin 3) : ℝ :=
  if h : k ∈ univ.filter (fun a => g a = false) then x (.inr (.inr ⟨k,h⟩)) else 0

def move (x : Point i j g) (b : Bool) (k : Fin ℓ) : ℝ :=
  if h : k ∈ middle i j then x (.inr (.inl (b, ⟨k,h⟩))) else 0

theorem delta_known (x : Point i j g) {k : Fin 3} (h : g k = true) :
    delta x k = 0 := by simp [delta,h]

def impulse (P : Population ℓ) (i : Fin ℓ) : Vec ℓ :=
  fun k => if k = i then (P.π i)⁻¹ else 0

def axis (P : Population ℓ) (i j : Fin ℓ) := impulse P i - impulse P j

theorem expect_axis (P : Population ℓ) (i j : Fin ℓ) : expect P (axis P i j) = 0 := by
  simp [expect,axis,impulse,mul_sub,sum_sub_distrib,(P.positive i).ne',(P.positive j).ne']

theorem tilted_axis (P : Population ℓ) (i j : Fin ℓ) :
    tilted P (axis P i j) = P.a i - P.a j := by
  simp [tilted,axis,impulse,mul_sub,sum_sub_distrib]
  have hi := P.positive i
  have hj := P.positive j
  field_simp

theorem expect_step (P : Population ℓ) (v w : Vec ℓ) (z : ℝ) :
    expect P (v + z • w) = expect P v + z * expect P w := by
  simp only [expect, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    mul_left_comm (P.π _) z, sum_add_distrib, ← mul_sum]

theorem tilted_step (P : Population ℓ) (v w : Vec ℓ) (z : ℝ) :
    tilted P (v + z • w) = tilted P v + z * tilted P w := by
  simp only [tilted, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    mul_left_comm (P.π _ * P.a _) z, sum_add_distrib, ← mul_sum]

def base (P : Population ℓ) (x : Point i j g) (b : Bool) : Vec ℓ :=
  let a := if b then rStar else 1
  let t := if b then delta x 2 else 0
  (fun k => a + move x b k) + (t - expect P (move x b)) • impulse P j

def q (P : Population ℓ) (x : Point i j g) : Vec ℓ :=
  base P x false + ((1 + x first - tilted P (base P x false)) / (P.a i - P.a j)) • axis P i j

def r (P : Population ℓ) (x : Point i j g) (z : ℝ) :=
  base P x true + z • axis P i j

theorem expect_base (P : Population ℓ) (x : Point i j g) (b : Bool) :
    expect P (base P x b) = if b then rStar + delta x 2 else 1 := by
  have hu : expect P (impulse P j) = 1 := by
    simp [expect, impulse, (P.positive j).ne']
  have hv (a : ℝ) : expect P (fun k => a + move x b k) = a + expect P (move x b) := by
    simp only [expect, mul_add, sum_add_distrib, ← sum_mul, P.total, one_mul]
  simp only [base, expect_step, hu, hv]
  cases b <;> simp

theorem expect_q (P : Population ℓ) (x : Point i j g) : expect P (q P x) = 1 := by
  simp [q, expect_step, expect_axis, expect_base]

theorem expect_r (P : Population ℓ) (x : Point i j g) (z : ℝ) :
    expect P (r P x z) = rStar + delta x 2 := by
  simp [r, expect_step, expect_axis, expect_base]

theorem cov_q (P : Population ℓ) (hij : i < j) (x : Point i j g) :
    tilted P (q P x) - 1 = x first := by
  rw [q, tilted_step, tilted_axis, div_mul_cancel₀ _ (sub_ne_zero.mpr (P.ordered hij).ne)]
  ring

theorem base_zero (P : Population ℓ) (b : Bool) :
    base P (0 : Point i j g) b = (fun _ => if b then rStar else 1) := by
  simp [base, move, delta, expect]

theorem q_zero (P : Population ℓ) :
    q P (0 : Point i j g) = fun _ => 1 := by
  simp [q, base_zero, tilted_const]

theorem base_mid (P : Population ℓ) (x : Point i j g) (b : Bool) (k : ↥(middle i j)) :
    base P x b k = (if b then rStar else 1) + x (.inr (.inl (b,k))) := by
  simp [base, impulse, (mem_erase.mp k.property).1, move, k.property]

theorem axis_mid (P : Population ℓ) (k : ↥(middle i j)) : axis P i j k = 0 := by
  obtain ⟨hj,hi⟩ := mem_erase.mp k.property
  simp [axis,impulse,hj,(mem_erase.mp hi).1]

end GraphClustering.Cube
end
