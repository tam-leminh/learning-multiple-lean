module

public import ProbeChange

/-! Summing the controls along the path through the first possible exit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable {d : Regime n p} {S : ℕ → Hist n p}


structure Along (d : Regime n p) (S : ℕ → Hist n p) : Prop where
  frames : ∀ i ≤ d.m, Ready i (S i)
  step : ∀ i, Move d i (S i) (S (i+1))
  good : ∀ i < d.m, Active d i (S i) → Good d i (S i) (S (i+1))
  budget : ∑ k ∈ range d.m, crossTerm d k (S k) (S (k+1)) ≤ d.κ*d.r

theorem along_sample {e : Start p} {w : Sample n p} (hw : ‖w.1‖ = 1)
    (h : Successful d e w) : Along d (fun i => (trial d e).state i w) := by
  refine ⟨fun i hi => run_ready _ _ hw (hi.trans d.nbig.le) (hi.trans_lt d.pbig),
    fun i => trial_move d e i w,?_,h.2.le⟩
  exact fun i hi hc => by_contra fun he => h.1 i hi ⟨hc,he⟩

def Before (d : Regime n p) (S : ℕ → Hist n p) (i : ℕ) :=
  ∀ k ≤ i, Below d k (S k)

def stepAlign (d : Regime n p) (S : ℕ → Hist n p) (i : ℕ) :=
  align d.a i (S i)

theorem Along.saved (h : Along d S) {j : ℕ} (hj : j ≤ i) :
    Q (S i) j = Q (S j) j := by
  induction i, hj using Nat.le_induction with
  | base => rfl
  | succ i h' ih =>
    rw [(h.step i).append.2,Function.update_of_ne (by omega : j ≠ i+1),ih]

theorem Along.spent_sum (h : Along d S) (i : ℕ) :
    spent d.a i (S i) = ∑ k ∈ range (i+1), stepAlign d S k ^ 2 := by
  refine sum_congr rfl fun k hk => ?_
  rw [stepAlign,align,align,h.saved (Nat.le_of_lt_succ (mem_range.mp hk))]

theorem Along.align_energy (h : Along d S) (hb : Below d i (S i)) :
    ∑ k ∈ range i, stepAlign d S k ^ 2 ≤ d.κ*d.r := by
  have hh := hb.2
  rw [h.spent_sum,sum_range_succ] at hh
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) hh

theorem Along.cross_energy (h : Along d S) (hi : i ≤ d.m)
    (ha : ∀ k < i, Active d k (S k)) :
    ∑ k ∈ range i, (cross d.a d.K k (S k) (S (k+1)))^2 ≤ d.κ*d.r := by
  refine le_trans ?_ h.budget
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (range_mono hi) ?_)
  · refine sum_congr rfl fun k hk => ?_
    rw [crossTerm,activePart,ite_eq_left (ha k (mem_range.mp hk))]
  · intro k _ _
    unfold crossTerm activePart
    split <;> positivity

def allowance (d : Regime n p) := 4*d.G^2*(d.κ*d.r)

theorem Along.total (h : Along d S) (hb : Below d i (S i)) {x y : ℕ → ℝ}
    (hx : ∀ k < i, |x k| ≤ d.G * (|stepAlign d S k| + y k))
    (hy : ∑ k ∈ range i, y k ^ 2 ≤ d.κ*d.r) :
    ∑ k ∈ range i, x k ^ 2 ≤ allowance d := by
  calc
    _ ≤ ∑ k ∈ range i, 2*d.G^2*(stepAlign d S k ^ 2 + y k ^ 2) := by
      refine sum_le_sum fun k hk => ?_
      have hu := pow_le_pow_left₀ (abs_nonneg _) (hx k (mem_range.mp hk)) 2
      rw [sq_abs,mul_pow] at hu
      refine hu.trans ?_
      have he : (|stepAlign d S k| + y k)^2 ≤ 2*(stepAlign d S k ^ 2 + y k ^ 2) := by
        nlinarith only [sq_nonneg (|stepAlign d S k|-y k),sq_abs (stepAlign d S k)]
      nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg d.G)]
    _ ≤ _ := by
      rw [← mul_sum,sum_add_distrib,allowance]
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (h.align_energy hb) hy) (sq_nonneg d.G)]

theorem Along.control (h : Along d S) (hi : i < d.m) (ha : Active d i (S i)) :
    Controlled d i (S i) (S (i+1)) :=
  (h.good i hi ha).control (h.step i) (h.frames i hi.le) ha

theorem Along.totals (h : Along d S) (hi : i ≤ d.m) (hb : Below d i (S i))
    (ha : ∀ k < i, Active d k (S k)) :
    (∑ k ∈ range i, hit d.a k (S (k+1)) ^ 2) ≤ allowance d ∧
    (∑ k ∈ range i, ⟪d.K d.a.s,W (S (k+1)) k⟫^2) ≤ allowance d ∧
    (∑ k ∈ range i, ⟪removed d.a k (S k),d.K (W (S (k+1)) k)⟫^2) ≤ allowance d := by
  have hc (k) (hk : k < i) := h.control (hk.trans_le hi) (ha k hk)
  have ht : ∑ _ ∈ range i, (d.ξ*d.r)^2 ≤ d.κ*d.r := by
    rw [sum_const,nsmul_eq_mul,card_range]
    have he : (i:ℝ) ≤ d.m := by exact_mod_cast hi
    nlinarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (d.ξ*d.r)),
      mul_le_mul_of_nonneg_right d.total d.rpos.le]
  refine ⟨h.total hb (y := fun _ => d.ξ*d.r) (fun k hk => (hc k hk).hit₁) ht,
    h.total hb (y := fun _ => d.ξ*d.r) (fun k hk => (hc k hk).hit₂) ht,
    h.total hb (y := fun k => |cross d.a d.K k (S k) (S (k+1))|)
      (fun k hk => (hc k hk).mixed) ?_⟩
  simpa only [sq_abs] using h.cross_energy hi ha

end GraphClustering.Probe
end
