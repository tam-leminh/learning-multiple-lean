module

public import GaussianShift
public import ProbeNull

/-! The three variance parameters and the normalized diagonal weights. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Three

variable {n p : ℕ}


abbrev GroupIndex := Fin 3
abbrev Triple := GroupIndex → ℝ

structure Law where
  q : Triple
  ν : ℝ
  lower : ∀ k, 0 ≤ q k
  upper : ∀ k, q k ≤ 2
  mean : ∑ k, q k = 3
  positive : 0 < ν
  boundary : ν^2 * ∑ k, q k ^ 2 = 3

def Law.f (θ : Law) (k : GroupIndex) := θ.ν * θ.q k
def Law.target (θ : Law) := θ.q 0 - θ.q 1
def dot (a b : Triple) := (∑ k, a k * b k)/3
def mag (a : Triple) := √(dot a a)
def gap (a b : Law) := mag (a.f-b.f)

theorem mag_sq (a : Triple) : mag a ^ 2 = dot a a := by
  apply Real.sq_sqrt
  exact div_nonneg (sum_nonneg fun k _ => mul_self_nonneg _) (by norm_num)

theorem dot_sq (a : Triple) : dot a a = (∑ k, a k^2)/3 := by simp [dot,sq]

theorem mag_lower (θ : Law) : 1 ≤ mag θ.q := by
  have h := sum_nonneg (s := (univ : Finset GroupIndex)) (fun k _ => sq_nonneg (θ.q k-1))
  simp only [sub_sq,sum_sub_distrib,sum_add_distrib,one_pow,mul_one,← mul_sum,
    θ.mean,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have hm := Real.sqrt_nonneg (dot θ.q θ.q)
  change 0 ≤ mag θ.q at hm
  have he := mag_sq θ.q
  rw [dot_sq] at he
  norm_num at h
  nlinarith

theorem Law.calibration (θ : Law) : θ.ν * mag θ.q = 1 := by
  have h := θ.positive
  have hb := mag_lower θ
  have he : (θ.ν * mag θ.q)^2 = 1 := by
    rw [mul_pow,mag_sq,dot_sq,← mul_div_assoc,θ.boundary]
    norm_num
  exact (sq_eq_one_iff.mp he).resolve_right (by nlinarith)

theorem Law.strength (θ : Law) : θ.ν ≤ 1 := by
  nlinarith [θ.calibration,θ.positive,mag_lower θ]

theorem Law.profile (θ : Law) (k : GroupIndex) : θ.f k = θ.q k / mag θ.q := by
  have h : 0 < mag θ.q := by linarith [mag_lower θ]
  rw [Law.f,eq_div_iff h.ne',mul_right_comm,θ.calibration,one_mul]

theorem Law.normed (θ : Law) : dot θ.f θ.f = 1 := by
  rw [dot_sq]
  simp only [Law.f,mul_pow,← mul_sum,θ.boundary]
  norm_num

theorem Law.range (θ : Law) (k : GroupIndex) : 0 ≤ θ.f k ∧ θ.f k ≤ 2 :=
  ⟨mul_nonneg θ.positive.le (θ.lower k),
    (mul_le_of_le_one_left (θ.lower k) θ.strength).trans (θ.upper k)⟩

theorem dot_gap (a b : Law) : dot a.f b.f = 1 - gap a b^2/2 := by
  have ha := a.normed
  have hb := b.normed
  rw [gap,mag_sq,dot_sq]
  rw [dot_sq] at ha hb
  simp only [Pi.sub_apply,sub_sq,sum_sub_distrib,sum_add_distrib,mul_assoc,← mul_sum]
  unfold dot
  linarith

theorem gap_bound (a b : Law) : 0 ≤ dot a.f b.f ∧ dot a.f b.f ≤ 1 :=
  ⟨div_nonneg (sum_nonneg (fun i _ => mul_nonneg (a.range i).1 (b.range i).1)) (by norm_num),
    by rw [dot_gap]; nlinarith [sq_nonneg (gap a b)]⟩

structure Rows (n : ℕ) where
  loc : Fin n → GroupIndex
  balanced : ∀ k, 3 * (univ.filter (fun i => loc i = k)).card = n

def Rows.part (r : Rows n) (k : GroupIndex) := univ.filter fun i => r.loc i = k

theorem Rows.split (r : Rows n) (a : Fin n → ℝ) :
    ∑ i, a i = ∑ k, ∑ i ∈ r.part k, a i := by
  simp only [Rows.part,sum_filter]
  rw [sum_comm (s := (univ : Finset GroupIndex))]
  simp

theorem Rows.average (r : Rows n) (a : Triple) :
    ∑ i, a (r.loc i) = n * ((∑ k, a k)/3) := by
  rw [r.split,← mul_div_assoc,mul_sum,sum_div]
  refine sum_congr rfl fun k _ => ?_
  have h : (3:ℝ) * (r.part k).card = n := by exact_mod_cast r.balanced k
  calc
    _ = ∑ _i ∈ r.part k, a k := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
    _ = _ := by rw [sum_const,nsmul_eq_mul,← h]; ring

end GraphClustering.Three
end
