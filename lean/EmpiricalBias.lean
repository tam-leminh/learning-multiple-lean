module

public import EmpiricalTest

/-! Uniform bias bounds and the probability of a given degree. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
open MeasureTheory GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Path
open scoped ENNReal
variable {i j : Fin n} {P : Population ℓ} {k : ℕ}
open ProbabilityTheory


theorem phi_le_one {a : ℝ} (ha : 0 ≤ a) (k : ℕ) : phi a k ≤ 1 := by
  have hu := (phi_hasSum a).summable.le_tsum k (fun _ _ => by unfold phi; positivity)
  rwa [(phi_hasSum _).tsum_eq] at hu

theorem phi_tail {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ R) (k : ℕ) :
    phi a k ≤ exp R/2^k := by
  rw [le_div_iff₀ (by positivity)]
  have he : phi a k * 2^k = exp a * phi (2*a) k := by
    rw [phi,phi,mul_pow,← mul_div_assoc,← mul_assoc,← exp_add,show a+ -(2*a) = -a by ring]
    ring
  rw [he]
  exact (mul_le_of_le_one_right (exp_pos _).le (phi_le_one (by positivity) k)).trans
    (exp_le_exp.mpr ha')

theorem target_bound (h : Valid η τ R) (F : Test ℓ) (P : Population ℓ) (k : ℕ) :
    |target η (F.avg P) k| ≤ 8 := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ u, labelWeight η u * 8) (sum_le_sum ?_)
    (by rw [← sum_mul,h.mass,one_mul])
  intro u _
  have ha := (h.rate u.1).1
  have hp := h.nonneg u
  have hh : 0 ≤ phi (η.2 u.1) k := by unfold phi; positivity
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_nonneg hh]
  exact (mul_le_of_le_one_right (by positivity) (phi_le_one ha _)).trans
    (mul_le_mul_of_nonneg_left (F.avg_bound P _) hp)

def Test.rate (F : Test ℓ) (P : Population ℓ) := target P.η (F.avg P)

theorem Test.bias [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) (i : Fin n) :
    |(∫ v, F.stat k i v ∂law P n) - F.rate P k| ≤ pairBudget R n/2^k := by
  rw [h.integrate (G := fun y => term (F.avg P) k y i) (F.meas_stat _ _)
    (F.stat_integrable h _ _) (F.stat_cond P k i)]
  exact single_coeff h.valid h.size (F.avg_bound P) _ _

theorem Test.bias_pair [NeZero ℓ] (F : Test ℓ) (h : Regime P n R) (k : ℕ) (hij : i ≠ j) :
    |(∫ v, F.stat k i v * F.stat k j v ∂law P n) - (F.rate P k)^2| ≤
      pairBudget R n/2^k/2^k := by
  rw [h.integrate (F := fun v => F.stat k i v * F.stat k j v)
    (G := fun y => term (F.avg P) k y i*term (F.avg P) k y j)
    ((F.meas_stat _ _).mul (F.meas_stat _ _)) (F.product_integrable h _ _ _)
    (F.stat_pair P k hij),sq]
  exact pair_coeff h.valid h.size hij (F.avg_bound P) (F.avg_bound P) _ _

def unit (ℓ : ℕ) : Test ℓ :=
  ⟨fun _ _ => 1,fun _ => continuous_const,fun _ _ _ => by norm_num⟩

theorem unit_rate (P : Population ℓ) : (unit ℓ).rate P = mass P.η := by
  ext k
  rw [Test.rate,target,Fintype.sum_prod_type,mass]
  refine sum_congr rfl fun i _ => ?_
  simp [Test.avg,unit,labelWeight]
  ring

theorem mass_tail (h : Valid η τ R) (k : ℕ) : mass η k ≤ exp R/2^k := by
  have hw : ∑ i, η.1 i = 1 := by
    have hh := h.mass
    rw [Fintype.sum_prod_type] at hh
    simpa only [labelWeight,Fintype.sum_bool,add_halves] using hh
  refine le_trans (b := ∑ i, η.1 i*(exp R/2^k)) (sum_le_sum ?_)
    (by rw [← sum_mul,hw,one_mul])
  intro i _
  have hp := h.nonneg (i,true)
  simp only [labelWeight] at hp
  exact mul_le_mul_of_nonneg_left (phi_tail (h.rate i).1 (h.rate i).2 k) (by linarith)

end GraphClustering.Empirical
end
