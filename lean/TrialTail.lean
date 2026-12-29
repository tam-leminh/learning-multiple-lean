module

public import TrialBlocks

/-! Tail bounds for the three types of interval checks. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {d : Regime n p} {b ψ c : ℝ} {q : Bool} {e : Start p}

def tail (d : Regime n p) (c : ℝ) := ex (-c*mass d)

structure Rates (d : Regime n p) (b ψ c : ℝ) : Prop extends Calibrated d b where
  mean : (TrialSearch.offset d)^2 ≤ floorVar d
  posψ : 0 < ψ
  smallψ : ψ * varCap d.L ≤ 1/100
  delta : c ≤ ψ*b^2/1000
  noise : c ≤ b^2/(256*varCap d.L)
  charge : c*mass d ≤ probRate d.L d.D d.ε d.κ*n*d.ξ^2*d.r^2
  energy : c ≤ energyRate d.L (b^2/80)/20
  radial : c * mass d ≤ p/64
  linear : c * mass d ≤ p*b^2*d.r^2/6400
  widthLower : 1/20 ≤ (width d.r:ℝ)*d.r

theorem tight_tail (h : Rates d b ψ c) (hband : band q d.r d.σ) :
    (trial d e).law {z | ¬ Tight d e z q b} ≤ ((d.m:ℝ≥0∞)+1)^2 * tail d c := by
  apply uniform_intervals
  intro j i _ hi
  have hJ : Ico j i ⊆ range d.m := fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hi)
  have hu := delta_tail e hband h.mean h.posψ h.smallψ _ hJ (b^2*mass d/1000)
  refine (measure_mono (fun _ hz => le_of_not_gt hz)).trans (hu.trans (ex_mono ?_))
  linarith only [mul_le_mul_of_nonneg_right h.delta (mass_pos d).le]

theorem noise_window (h : Rates d b ψ c) (J : Finset ℕ) (hJ : J ⊆ range d.m)
    (hw : J.card ≤ 2*width d.r) :
    (trial d e).law {z | b*d.r/8 ≤ |∑ k ∈ J, noiseAt d e k z|} ≤ 2*tail d c := by
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hr := d.rpos
  have hb := h.pos
  have hv := cap_pos d
  let t := n*b*d.r^2/(16*varCap d.L)
  have ht : 0 < t := by unfold t; positivity
  refine (trial d e).block_tail (mζ d) d.nbig.le d.pbig.le hJ ht
    (a := t^2*(varCap d.L/n)) ?_ ?_
  · intro u hu i hi
    rw [← hu,sq_abs]
    exact ζ_cost d e (mem_range.mp (hJ hi)) u
  have hm : (J.card:ℝ)*d.r ≤ 1 := by
    have hw' : (J.card:ℝ) ≤ 2*width d.r := by exact_mod_cast hw
    linarith only [mul_le_mul_of_nonneg_right hw' hr.le,h.widthCap]
  have hx : (J.card:ℝ)*(t^2*(varCap d.L/n)) ≤ b^2/(256*varCap d.L)*mass d := by
    unfold t mass
    field_simp
    linarith
  have hy : t*(b*d.r/8) = 2*(b^2/(256*varCap d.L))*mass d := by
    unfold t mass
    field_simp
    ring
  linarith only [hx,hy,mul_le_mul_of_nonneg_right h.noise (mass_pos d).le]

theorem mild_tail (h : Rates d b ψ c) :
    (trial d e).law {z | ¬ Mild d e z b} ≤ ((d.m:ℝ≥0∞)+1)^2 * (2*tail d c) := by
  apply uniform_intervals
  intro j i _ hi
  have hJ : Ico j i ⊆ range d.m := fun k hk => mem_range.mpr ((mem_Ico.mp hk).2.trans_le hi)
  by_cases hj : i ≤ j + 2*width d.r
  · refine le_trans (measure_mono ?_) (noise_window h _ hJ (by rw [Nat.card_Ico]; omega))
    intro z hz
    exact le_of_not_gt (fun hgt => hz fun _ => hgt)
  simp [hj]

theorem charge_bound (h : Rates d b ψ c) :
    charge d ≤ 12*(d.m:ℝ≥0∞)*tail d c := by
  unfold charge probCost tail
  exact mul_le_mul_right (ex_mono (by linarith only [h.charge])) _

theorem accurate_tail (h : Rates d b ψ c) (hs : SignalBounds d e (1/100)) :
    (trial d e).law {z | ¬ Accurate d e z b} ≤
      (d.m:ℝ≥0∞) * (12*(d.m:ℝ≥0∞)*tail d c + 2*tail d c) := by
  let E := fun j => {z | EnergyMiss d e (block d.r j) (b^2/80) z}
  let J := range (d.m / width d.r)
  refine (measure_mono (t := ⋃ j ∈ J, E j) ?_).trans
    ((measure_biUnion_finset_le _ _).trans ?_)
  · intro z hz
    by_contra hn
    exact hz fun j hj hj' => hn (Set.mem_iUnion₂.mpr ⟨j,hj,hj'⟩)
  have hb := h.pos
  have hu : 0 < b^2/80 := by positivity
  have hv := energy_pos d.Lpos hu
  have h₁ : (J.card:ℝ≥0∞) ≤ d.m := by
    rw [show J.card = d.m / width d.r from card_range _]
    exact_mod_cast Nat.div_le_self d.m (width d.r)
  refine (sum_le_sum (g := fun _ => 12*(d.m:ℝ≥0∞)*tail d c + 2*tail d c) ?_).trans ?_
  · intro j hj
    refine (hs.energy (block_valid hj) hu).trans
      (add_le_add (charge_bound h) (mul_le_mul_right (ex_mono ?_) _))
    rw [block_card]
    have h₂ := mul_le_mul_of_nonneg_left h.widthLower
      (mul_nonneg hv.le (mass_pos d).le)
    have h₃ := mul_le_mul_of_nonneg_right h.energy (mass_pos d).le
    unfold mass at h₂ h₃ ⊢
    linarith only [h₂,h₃]
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_left h₁ _

end GraphClustering.TrialSearch
end
