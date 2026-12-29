module

public import PairedSurvivalCoupling
public import SearchLimit

/-! Uniform application of Corollary 23(i) with two sets of prefixes per
replicate. The simultaneous coupling costs only the quoted exponential
error at the stated cutoff. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


def Couple (m n J : ℕ) (B C T : ℝ) :=
  ∀ {p : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p},
    Side n p B → ∀ hr : ∀ u r, Regular B (A u r) (x u r),
    (∀ u r, |(x u r).rate (A u r)| ≤ 1 + C*log n*(n:ℝ)^(-1/3:ℝ)) →
    ∃ ρ : Measure (PairSource m n p J), Coupling.Coupled ρ ∧
      ρ.real (Coupling.failure (4^J) (array J (fun u r => (hr u r).symm) x)
        Prod.snd (1/m)) ≤ Coupling.coefficient C (1/m) * exp (-T^(1/4:ℝ)/4)

theorem couple_event {T : ℕ → ℝ} (hm : 0 < m) (hB : 1 ≤ B)
    (hC : B^2 ≤ C) (ht : Tendsto T atTop atTop)
    (ht' : ∀ᶠ n in atTop, T n ≤ log n / 6) :
    ∀ᶠ n in atTop, Couple m n (boundaryHorizon (T n)) B C (T n) := by
  have hBC : B ≤ C := by nlinarith
  have h₀ := Coupling.corollary23_rate zero_lt_one (hB.trans hBC) zero_le_one 1 ht ht'
  filter_upwards [h₀, SearchLimit.prefix_count (2*m) ht,
    tendsto_natCast_atTop_atTop.eventually
      (tendsto_log_atTop.eventually (eventually_ge_atTop 1))] with n hn hs hl
  intro p A x hp hr hu
  let _ : NeZero p := ⟨hp.hp.ne'⟩
  let J := boundaryHorizon (T n)
  let H := array J (fun u r => (hr u r).symm) x
  have hd (i) : Diag.Hyp (Coupling.cutoff 1 (T n)) C ((log n)^(1:ℝ)) (H i) := by
    rw [rpow_one]
    exact (hr _ _).hyp hB hp.hn hC hl (hu _ _) _ _
  have hc : (Fintype.card (Slot J × Fin m):ℝ) ≤ exp (1 * Coupling.eighth (T n)) := by
    refine le_trans (le_of_eq ?_) hs
    simp only [Slot, J, Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul]
    ring
  have he := hn H Prod.snd (aspect hp hBC) hd hc
  rw [Coupling.cutoff,Coupling.horizon_one] at he
  obtain ⟨ρ,hρ,hf⟩ := he
  refine ⟨ρ,hρ,?_⟩
  simpa only [Coupling.quarter,neg_mul,one_mul] using hf (1/m) (by positivity)

theorem horizon_event {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    ∀ᶠ n in atTop, 0 < T n ∧ T n ≤ 2 * (boundaryHorizon (T n):ℝ) ∧
      ∀ j : ℕ, (j:ℝ) ≤ T n^(1/8:ℝ) → j ≤ boundaryHorizon (T n)/2 := by
  have hs := (boundaryHorizon_scale_tendsto ht).eventually_const_lt
    (show (1:ℝ)/2 < 1 by norm_num)
  have ha := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1-1/8)).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hs,
    ha.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with n hn hu hv
  have hh : T n ≤ 2 * (boundaryHorizon (T n):ℝ) := by
    have hl : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [(lt_div_iff₀ hn).mp hu,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (boundaryHorizon (T n)))]
  refine ⟨hn,hh,?_⟩
  intro j hj
  simp only [Function.comp_apply,neg_sub,rpow_sub_one hn.ne'] at hv
  rw [Nat.le_div_iff_mul_le (by decide)]
  have hj' : (j:ℝ) * 2 ≤ (boundaryHorizon (T n):ℝ) := by
    linarith only [hj,(div_lt_iff₀ hn).mp hv,hh]
  exact_mod_cast hj'

end GraphClustering.Replicate.Paired
end
