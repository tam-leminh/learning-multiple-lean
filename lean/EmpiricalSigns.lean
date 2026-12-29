module

public import EmpiricalPowers

/-! Simultaneous sign, degree and propensity estimates on one event. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}
open ProbabilityTheory
variable {K ε : ℝ}
open GraphClustering.Pressure
variable {p q : ℕ → ℝ} {d : Fin n → ℕ} {w : Fin n → ℝ}
open GraphClustering.PairCount


def signTest (a : Fin ℓ → ℝ) (ha : ∀ i, |a i| ≤ 1) : Test ℓ where
  val u _ := a u.1*bit u.2
  cont _ := continuous_const
  bound u _ _ := by rw [abs_mul,abs_bit,mul_one]; exact (ha _).trans (by norm_num)

theorem sign_rate (P : Population ℓ) (a : Fin ℓ → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    (signTest a ha).rate P = fun _ => 0 := by
  ext k
  rw [Test.rate,target,Fintype.sum_prod_type]
  refine sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool]
  simp [Test.avg,signTest,labelWeight,bit]

def scaled (P : Population ℓ) (R : ℝ) (i : Fin ℓ) := P.η.2 i / R

theorem scaled_le (h : Valid P.η P.τ R) (i : Fin ℓ) : |scaled P R i| ≤ 1 := by
  have hh := zero_lt_one.trans_le h.big
  rw [scaled,abs_div,abs_of_nonneg (h.rate i).1,abs_of_pos hh]
  exact (div_le_one hh).mpr (h.rate i).2

def signs (v : Vertex n ℓ) (i : Fin n) := (v.1.1 i).2

def signalSum (P : Population ℓ) (x : Fin n → Label ℓ) :=
  ∑ i, P.η.2 (x i).1 * bit (x i).2

theorem sign_sum {v : Vertex n ℓ}
    (h : (signTest (fun _ => 1) (ℓ := ℓ) (by simp)).close P ε v) :
    |∑ i, (deg v i:ℝ)*bit (signs v i)| ≤ ε := by
  rw [Test.close,sign_rate] at h
  simpa only [Test.atVertex,signTest,one_mul,signs] using signed_degree h

theorem signal_sum (h : Valid P.η P.τ R) {v : Vertex n ℓ}
    (h₁ : (signTest (scaled P R) (scaled_le h)).close P ε v) :
    |signalSum P v.1.1| ≤ R*ε := by
  have hp := zero_lt_one.trans_le h.big
  rw [Test.close,sign_rate] at h₁
  have hu := signed_total h₁
  have he : ∑ i, (signTest (scaled P R) (scaled_le h)).atVertex v i =
      signalSum P v.1.1/R := by
    rw [signalSum,sum_div]
    exact sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _
  rw [he,abs_div,abs_of_pos hp] at hu
  exact (div_le_iff₀' hp).mp hu

def checks (h : Valid P.η P.τ R) : Fin 6 → Test ℓ :=
  ![unit ℓ, powerTest ℓ 1 (by decide), powerTest ℓ 2 (by decide), powerTest ℓ 4 (by decide),
    signTest (fun _ => 1) (by simp), signTest (scaled P R) (scaled_le h)]

def pass (h : Valid P.η P.τ R) (ε : ℝ) (v : Vertex n ℓ) :=
  (∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2) ∧ ∀ j, (checks h j).close P ε v

theorem pass_measurable (h : Valid P.η P.τ R) (ε : ℝ) :
    MeasurableSet {v : Vertex n ℓ | pass h ε v} := by
  simp only [pass,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun i => ((measurable_pi_apply i).comp measurable_snd)
    measurableSet_Icc)).inter (MeasurableSet.iInter fun j => (checks h j).meas_close P ε)

theorem pass_bound [NeZero ℓ] (h : Regime P n R) (hK : 0 < K) :
    law P n {v | ¬pass h.valid (K*√n) v} ≤ ENNReal.ofReal (6*(cost R/K)) := by
  have hs : law P n {v | ¬(∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2)} = 0 :=
    ae_iff.mp (vertexLaw_support P.η P.τ P.support)
  let A (j : Fin 6) := {v : Vertex n ℓ | ¬(checks h.valid j).close P (K*√n) v}
  have hu : law P n (⋃ j, A j) ≤ ENNReal.ofReal (6*(cost R/K)) := by
    refine (measure_iUnion_le A).trans ?_
    rw [tsum_fintype]
    refine (sum_le_sum (fun j _ => (checks h.valid j).close_bound h hK)).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine le_trans (measure_mono (t := {v | ¬(∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2)} ∪ ⋃ j, A j)
    ?_) ((measure_union_le _ _).trans (by rw [hs,zero_add]; exact hu))
  intro v hv
  by_cases hv' : ∀ i, v.2 i ∈ Set.Icc (0:ℝ) 2
  · apply Or.inr
    apply Set.mem_iUnion.mpr
    exact not_forall.mp (fun hpass => hv ⟨hv',hpass⟩)
  · exact Or.inl hv'

structure Statistics (P : Population ℓ) (R ε : ℝ) (v : Vertex n ℓ) : Prop where
  good : Good P.η (given P) (deg v) (root v.2) (9*ε)
  total : |(size (deg v):ℝ)-n*P.D| ≤ ε
  signed : |∑ i, (deg v i:ℝ)*bit (signs v i)| ≤ ε
  weighted : |signalSum P v.1.1| ≤ R*ε

theorem pass_stats [NeZero ℓ] (h : Valid P.η P.τ R) (hε : 0 ≤ ε) {v : Vertex n ℓ}
    (hv : pass h ε v) : Statistics P R ε v :=
  ⟨powers_good hε hv.1 (hv.2 0) (hv.2 1) (hv.2 2) (hv.2 3),
    degree_sum (count_close (hv.2 0)),sign_sum (hv.2 4),signal_sum h (hv.2 5)⟩

theorem Statistics.balanced {v : Vertex n ℓ} (hs : Statistics P R (K*√n) v)
    (hδ : 0 < δ) (hd : 2*δ ≤ P.D) (hn : K*√n ≤ δ*n) (hk : 0 ≤ K) :
    δ*n ≤ (size (deg v):ℝ) ∧ BalancedSigns (deg v) (signs v) (K/√δ) := by
  have hh : δ*n ≤ (size (deg v):ℝ) := by
    linarith only [(abs_le.mp hs.total).1,hn,mul_le_mul_of_nonneg_right hd
      (show 0 ≤ (n:ℝ) by positivity)]
  refine ⟨hh,hs.signed.trans ?_⟩
  refine le_trans (b := K/√δ * √(δ*n)) ?_ (by gcongr)
  rw [Real.sqrt_mul hδ.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end GraphClustering.Empirical
end
