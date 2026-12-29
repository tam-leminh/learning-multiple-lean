module

public import ShortGaussianSlices
public import ShortGaussianClock
public import Lemma16Second
public import SearchLimitBrownian

/-! Comparison with one Brownian path through the good candidates.
All constants are uniform over the lists, directions and Gaussian laws. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortGaussian

open GraphClustering.Cycle GaussianPath

variable {Ω I : Type} [MeasurableSpace Ω] [Fintype I]
variable {μ : Measure Ω} {G : Ω → I → ℝ} {m d l : ℕ} {v : I → ℕ}
variable {B A y b : ℝ}

abbrev Steps (l : ℕ) := ↥(Icc 1 l)

def drift (l : ℕ) (A : ℝ) (j : Steps l) := A + searchPenalty j.val

structure Regular (μ : Measure Ω) (G : Ω → I → ℝ) (v : I → ℕ) (m : ℕ) : Prop where
  law : HasGaussianLaw G μ
  mean : ∀ i, (∫ ω, G ω i ∂μ) = 0
  diag : ∀ i, cov[fun ω => G ω i,fun ω => G ω i; μ] = cycleTime m (v i)
  lower : ∀ i j, 0 ≤ cov[fun ω => G ω i,fun ω => G ω j; μ]
  upper : ∀ i j, cov[fun ω => G ω i,fun ω => G ω j; μ] ≤ cycleTime m (min (v i) (v j))

def PathBound (m : ℕ) (K : ℝ) : Prop :=
  ∀ (l : ℕ) (b : ℝ), 0 < l → 0 ≤ b →
    SearchLimit.law.real {ω | ∀ j ∈ Icc 1 l,
      ω (time m j) ≤ b + 100 * (j:ℝ)^(1/4:ℝ)} ≤ K * (1+b) / √(l:ℝ)

theorem path_bound (hm : 0 < m) : ∃ K : ℝ, 0 < K ∧ PathBound m K := by
  obtain ⟨K,hK,h⟩ := lemma16_second.{0} 100 ((m:ℝ)/4) (2*m) (by norm_num) (by positivity)
  refine ⟨K,hK,fun l b hl hb => h SearchLimit.pre_brownian (time m) l b ?_ hl hb
    (fun i _ => time_step _ _)⟩
  apply NNReal.eq
  change cycleTime m 0 = 0
  simp [cycleTime]

theorem path_law (m l : ℕ) :
    HasGaussianLaw (fun (ω : ℝ≥0 → ℝ) (j : Steps l) => ω (time m j.val)) SearchLimit.law :=
  read_law (SearchLimit.pre_brownian.isGaussianProcess.hasGaussianLaw
    (GaussianPath.support (fun j : Steps l => time m j.val)))
    (point (fun j : Steps l => time m j.val))

theorem Regular.compare (h : Regular μ G v m) (w : Steps l → I)
    (hw : ∀ j, v (w j) = j.val) (a : Steps l → ℝ) :
    μ.real {ω | ∀ j, G ω (w j) ≤ a j} ≤
      SearchLimit.law.real {ω | ∀ j, ω (time m j.val) ≤ a j} := by
  refine GaussianOrder.rectangle_covariance (read_law h.law w) (path_law m l)
    (fun j => h.mean (w j)) (fun j => SearchLimit.pre_brownian.integral_eval _) ?_ ?_ a
  · intro j
    refine (h.diag _).trans ?_
    rw [hw]
    exact (SearchLimit.pre_brownian.covariance_fun_eval (time m j.val) (time m j.val)).trans (congrArg NNReal.toReal
      (min_self _)) |>.symm
  intro i j _
  refine (h.upper _ _).trans_eq ?_
  rw [hw, hw]
  exact ((SearchLimit.pre_brownian.covariance_fun_eval (time m i.val) (time m j.val)).trans
    (congrArg NNReal.toReal (time_mono m).map_min.symm)).symm

variable {K : ℝ}

theorem Regular.low_le (h : Regular μ G v m) (w : Steps l → I)
    (hw : ∀ j, v (w j) = j.val) (hA : 0 ≤ A) (hK : 0 < K) (hp : PathBound m K)
    (hl : 0 < l) (hy : 0 ≤ y) :
    μ.real (low G w (drift l A) y) ≤ K * (1+A) / √(l:ℝ) * (1+y) := by
  refine (h.compare w hw (fun j => y + drift l A j)).trans ?_
  refine (measureReal_mono ?_).trans ((hp l (y+A) hl (by positivity)).trans ?_)
  · intro ω hω j hj
    have h' := hω ⟨j,hj⟩
    change ω (time m j) ≤ y + (A + searchPenalty j) at h'
    linarith only [h',penalty_small (mem_Icc.mp hj).1]
  rw [div_mul_eq_mul_div,mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by nlinarith) hK.le) (sqrt_nonneg _)

def riskFactor (m : ℕ) (K A B : ℝ) :=
  K * (1+A) * (1 + budget m B * ∑' k, weight k)

theorem riskFactor_nonneg (m : ℕ) (hK : 0 < K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ riskFactor m K A B :=
  mul_nonneg (by positivity) (add_nonneg zero_le_one
    (mul_nonneg (budget_nonneg m hB) (tsum_nonneg weight_nonneg)))

theorem Regular.bad_le (h : Regular μ G v m) (hm : m = 2*d) (hl : 0 < l)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 < K) (hp : PathBound m K)
    (hv : ∀ i, v i ∈ Icc 1 l)
    (hc : ∀ j ∈ Icc 1 l, ((univ.filter fun i => v i = j).card:ℝ) ≤ B*((2:ℝ)^j)^d)
    (w : Steps l → I) (hw : ∀ j, v (w j) = j.val) (hb : 0 ≤ b) :
    μ.real (bad G w (drift l A) (fun i => cycleTime m (v i))
      (fun i => searchPenalty (v i)) b) ≤ riskFactor m K A B * (1+b) / √(l:ℝ) := by
  refine (bad_bound h.law h.mean h.diag (fun i j => h.lower i (w j))
    (B := K * (1+A) / √(l:ℝ)) (by positivity) hb
    (fun _ hy => h.low_le w hw hA hK hp hl hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (total_price hm hB v hv hc) (tsum_nonneg weight_nonneg)))
      (by positivity)).trans_eq ?_
  unfold riskFactor
  ring

end GraphClustering.ShortGaussian
end
