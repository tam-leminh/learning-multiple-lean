module

public import ReplicateCut

/-! Pairwise deterministic error estimates used by the joint barriers. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]
variable {P Q : Model G X n p} {g : Fin m → G}
variable {f k : Cut G X m n p}
variable {b B R : ℝ} {t : Design b B} {A A' : G → Op n}
variable {j J : ℕ} {κ : ℕ → ℝ} {x z : Fin m → X}
variable {l Δ e C C₀ : ℝ} {a : X → Spike n p}

/-- The coefficients in the cycle and probe estimates may refer to a
partner. The residual tests themselves use only the first weight and direction. -/
structure Forms (P Q : Model G X n p) (A : G → Op n) (a : X → Spike n p)
    (b l Δ e : ℝ) : Prop where
  level : 0 ≤ l
  distance : 0 ≤ Δ
  dir : ∀ o u, P.a o u ≠ 0 → P.w u ≠ 0
  mean : ∀ u, Q.M u = data (a u)
  aligned : ∀ u, (a u).t = direction (Q.w u)
  regular : ∀ o v, Q.a o v ≠ 0 → Regular b (A o) (a v)
  rate : ∀ o v, Q.a o v ≠ 0 → |(a v).rate (A o) - √l * (1-Δ^2/2)| ≤ e

theorem sqrt_sub {l : ℝ} (hl : 0 ≤ l) : |1-√l| ≤ |1-l| := by
  have h := Real.sq_sqrt hl
  have h₁ := Real.sqrt_nonneg l
  have he : 1-l = (1-√l)*(1+√l) := by nlinarith
  rw [he,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1+√l)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

theorem rate_error {v : ℝ} (hl : 0 ≤ l) (hu : √l ≤ 2)
    (he : |v - √l * (1-Δ^2/2)| ≤ e) :
    |v-1| ≤ e + |1-l| + Δ^2 := by
  have h := sqrt_sub hl
  have hp := Real.sqrt_nonneg l
  have ha := mul_le_mul_of_nonneg_right hu (sq_nonneg Δ)
  have hb := mul_nonneg hp (sq_nonneg Δ)
  rw [abs_le] at he h ⊢
  constructor <;> linarith only [he,h,ha,hb,sq_nonneg Δ]

theorem rate_upper {v : ℝ} (hl : 0 ≤ l) (hv : 0 ≤ v)
    (he : |v - √l * (1-Δ^2/2)| ≤ e) :
    |v| ≤ 1 + (e + max (l-1) 0) := by
  rw [abs_of_nonneg hv]
  have hr : √l ≤ 1 + max (l-1) 0 := by
    have hh := Real.sq_sqrt hl
    rcases le_total l 1 with hl'|hl'
    · have hm := le_max_right (l-1) 0
      nlinarith
    · have hm := le_max_left (l-1) 0
      nlinarith
  linarith only [hr,(abs_le.mp he).2,mul_nonneg (Real.sqrt_nonneg l) (sq_nonneg Δ)]

def spacing (j : ℕ) : ℝ := ((2:ℝ)^j)⁻¹

theorem spacing_pos (j : ℕ) : 0 < spacing j := by unfold spacing; positivity

theorem spacing_sq (j : ℕ) : (4:ℝ)^j * spacing j ^ 2 = 1 := by
  rw [spacing,inv_pow,← pow_mul,mul_comm j, pow_mul,
    show (2:ℝ)^2 = 4 by norm_num,mul_inv_cancel₀ (by positivity)]

theorem tight_rate {v : ℝ} (hl : 0 ≤ l) (hu : √l ≤ 2) (hD : 0 ≤ Δ)
    (he : |v - √l * (1-Δ^2/2)| ≤ e)
    (hj : 1 ≤ j) (hΔ : Δ ≤ spacing j)
    (hJ : (4:ℝ)^j*(e+|1-l|) ≤ 1) : (4:ℝ)^j*|v-1| ≤ 2 ∧ 0 ≤ v := by
  have ht : (4:ℝ)^j*|v-1| ≤ 2 := by
    refine (mul_le_mul_of_nonneg_left (rate_error hl hu he) (by positivity : 0 ≤ (4:ℝ)^j)).trans ?_
    rw [mul_add]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hD hΔ 2) (by positivity : 0 ≤ (4:ℝ)^j)
    rw [spacing_sq] at hh
    linarith only [hJ,hh]
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hj)
    (abs_nonneg (v-1))
  rw [pow_one] at hh
  exact ⟨ht,by linarith only [ht,hh,neg_le_abs (v-1)]⟩

theorem Forms.means_eq (h : Forms P Q A a b l Δ e) (z : Fin m → X) :
    means Q z = fun i => data (a (z i)) := funext fun _ => h.mean _

def cost (m j : ℕ) (k : ℝ) := ENNReal.ofReal (tailConst m 2) * ex (-cycleTime m j/2 + k)

structure ScoreRange (n m J : ℕ) (b l e : ℝ) (κ : ℕ → ℝ) : Prop where
  high : √l ≤ 2
  horizon : J ≤ searchHorizon n
  drift : ∀ j ≤ J, (4:ℝ)^j*(e+|1-l|) ≤ 1
  estimates : ∃ C C₀, ScoreReady m n b C C₀ ∧
    e + max (l-1) 0 ≤ C*log n*(n:ℝ)^(-1/3:ℝ) ∧
    ∀ j ∈ Icc 1 J, cycleTime m j + |κ j| ≤ C₀ * log n

theorem score_barrier (h : Forms P Q A a b l Δ e) (hs : Side n p b)
    (hk : Bounded k) (hr : ScoreRange n m J b l e κ)
    (hj : j ∈ Icc 1 J) (hΔ : Δ ≤ spacing j) :
    Barrier P Q (restrict t R P A J κ) k (fun _ => cost m j (κ j)) := by
  intro g x z _ hz
  obtain ⟨C,C₀,ho,he,hk'⟩ := hr.estimates
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  have hb (i : Fin m) := tight_rate h.level hr.high h.distance (h.rate (g i) (z i) (hz i))
    h1 hΔ (hr.drift j h2)
  have hu (i : Fin m) := rate_upper h.level (hb i).2 (h.rate (g i) (z i) (hz i))
  refine (both_score hk hj).trans ?_
  rw [h.means_eq]
  exact ho p hs (A ∘ g) (a ∘ z) (fun i => h.regular _ _ (hz i))
    (fun i => (hu i).trans (by linarith only [he])) j h1 (h2.trans hr.horizon)
    (fun i => (hb i).1) _ (hk' j hj)


end GraphClustering.Replicate
end
