module

public import CouplingGaussian
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! Summable bounds on the increments of a pre-Brownian process. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}
variable {s t : ℝ≥0} {n M : ℕ}


def step (n : ℕ) : ℝ := 1 / 4 ^ n

def allowance (n : ℕ) : ℝ := (8 * n + 2) / 2 ^ n

def bound (n : ℕ) : ℝ := 2 * exp (n * (-8))

theorem step_pos (n : ℕ) : 0 < step n := by unfold step; positivity

theorem step_next (n : ℕ) : step (n + 1) ≤ step n := by
  unfold step
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

theorem allowance_sum : Summable allowance := by
  have h : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have h₁ := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 8
  have h₂ := (summable_geometric_of_norm_lt_one h).mul_left 2
  refine (h₁.add h₂).congr fun i => ?_
  simp only [allowance, pow_one,one_div,inv_pow]
  ring

theorem rate_small : 16 * exp (-8) < 1 := by
  rw [exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _), one_mul]
  have h : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  calc
    (16 : ℝ) < 2 ^ 8 := by norm_num
    _ ≤ (exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) h _
    _ = exp 8 := by rw [← exp_natCast_mul]; norm_num

theorem bound_sum : Summable bound := by
  unfold bound
  simp only [exp_natCast_mul]
  exact (summable_geometric_of_lt_one (exp_pos _).le (exp_lt_one_iff.mpr (by norm_num))).mul_left _

theorem upper_increment (h : IsPreBrownianReal X P) (hd : dist s t ≤ 4 * step n) :
    P.real {ω | allowance n ≤ X s ω - X t ω} ≤ exp (n * (-8)) := by
  have he := (h.hasLaw_sub s t).measureReal_eq (p := fun x => allowance n ≤ x) measurableSet_Ici
  have hc := measure_ge_le_exp_mul_mgf (X := id) (allowance n)
    (by positivity : 0 ≤ (2:ℝ)^n)
    (integrable_exp_mul_gaussianReal (μ := 0) (v := nnDist s.val t.val) ((2:ℝ)^n))
  rw [mgf_gaussianReal HasLaw.id,← exp_add] at hc
  refine he.le.trans (hc.trans (exp_le_exp.mpr ?_))
  rw [coe_nnDist,zero_mul,zero_add,← pow_mul,mul_comm n 2,pow_mul,show (2:ℝ)^2 = 4 by norm_num]
  have hu : dist (s : ℝ) (t : ℝ) * 4^n ≤ 4 := by
    rw [NNReal.dist_eq,step,← mul_div_assoc,mul_one] at hd
    rw [Real.dist_eq]
    exact (le_div_iff₀ (by positivity)).mp hd
  rw [allowance,neg_mul,mul_div_cancel₀ _ (by positivity)]
  linarith! only [hu]

theorem increment (h : IsPreBrownianReal X P) (hd : dist s t ≤ 4 * step n) :
    P.real {ω | allowance n < dist (X s ω) (X t ω)} ≤ bound n := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  rw [bound,two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add (upper_increment h hd) (upper_increment h ((dist_comm t s).le.trans hd))))
  intro ω hω
  change allowance n < dist (X s ω) (X t ω) at hω
  rw [Real.dist_eq,lt_abs] at hω
  rcases hω with h₁|h₂
  · exact Or.inl h₁.le
  · exact Or.inr (by change allowance n ≤ X t ω - X s ω; linarith)

theorem grid_bound_sum (M : ℕ) : Summable (fun n =>
    (Fintype.card (Fin (M * 4^n) × Fin (M * 4^(n+1))) : ℝ) * bound n) := by
  have h := summable_geometric_of_lt_one (by positivity) rate_small
  refine (h.mul_left (8 * M^2 : ℝ)).congr fun n => ?_
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    bound, exp_natCast_mul, mul_pow, pow_succ]
  rw [show (16:ℝ) = 4^2 by norm_num, ← pow_mul, mul_comm 2 n, pow_mul]
  ring

theorem eventually_avoid [IsFiniteMeasure P] {E : ℕ → Set Ω} {R : ℕ → ℝ}
    (hs : Summable R) (he : ∀ n, P.real (E n) ≤ R n) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∉ E n := by
  have hh := (hs.of_nonneg_of_le (fun _ => measureReal_nonneg) he).tsum_ofReal_ne_top
  simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  exact ae_eventually_notMem hh

def tick (n k : ℕ) : ℝ≥0 := k / 4 ^ n

def index (n : ℕ) (t : ℝ≥0) := ⌊(t:ℝ) * 4^n⌋₊

def snap (n : ℕ) (t : ℝ≥0) := tick n (index n t)

theorem index_lt (ht : t < M) (n : ℕ) : index n t < M * 4^n := by
  have h := Nat.floor_le (show 0 ≤ (t : ℝ) * 4^n by positivity)
  have hM : (t : ℝ) < M := by exact_mod_cast ht
  unfold index
  exact_mod_cast h.trans_lt (mul_lt_mul_of_pos_right hM (by positivity : 0 < (4:ℝ)^n))

theorem snap_close (n : ℕ) (t : ℝ≥0) : dist t (snap n t) ≤ step n := by
  rw [NNReal.dist_eq, step, snap, tick, NNReal.coe_div, NNReal.coe_natCast,
    NNReal.coe_pow, NNReal.coe_ofNat, abs_le]
  have h₁ := Nat.floor_le (show 0 ≤ (t : ℝ) * 4^n by positivity)
  have h₂ := Nat.lt_floor_add_one ((t : ℝ) * 4^n)
  unfold index
  generalize ⌊(t : ℝ) * 4^n⌋₊ = k at *
  constructor <;> field_simp <;> linarith

theorem snap_pair (h : dist s t < step n) : dist (snap n s) (snap (n+1) t) ≤ 4 * step n := by
  have hs := (dist_comm _ _).le.trans (snap_close n s)
  have ht := (snap_close (n+1) t).trans (step_next n)
  refine (dist_triangle4 _ s t _).trans ?_
  linarith [step_pos n]

theorem ae_snap (h : IsPreBrownianReal X P) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n => X (snap n t) ω) atTop (𝓝 (X t ω)) := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  have he := eventually_avoid (P := P)
    (E := fun n => {ω | allowance n < dist (X t ω) (X (snap n t) ω)}) bound_sum
    (fun n => increment h ((snap_close n t).trans (by linarith [step_pos n])))
  filter_upwards [he] with ω hω
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hω, allowance_sum.tendsto_atTop_zero.eventually_lt_const hε] with n hn hh
  rw [dist_comm]
  exact (le_of_not_gt hn).trans_lt hh

def Good (f : ℝ≥0 → ℝ) (M n : ℕ) :=
  ∀ s t : ℝ≥0, s < M → t < M → dist s t < step n →
    dist (f (snap n s)) (f (snap (n+1) t)) ≤ allowance n

theorem ae_good (h : IsPreBrownianReal X P) :
    ∀ᵐ ω ∂P, ∀ M : ℕ, ∀ᶠ n in atTop, Good (X · ω) M n := by
  let _ := h.isGaussianProcess.isProbabilityMeasure
  refine ae_all_iff.mpr fun M => ?_
  let E (n : ℕ) (p : Fin (M * 4^n) × Fin (M * 4^(n+1))) :=
    {ω | dist (tick n p.1) (tick (n+1) p.2) ≤ 4 * step n ∧
      allowance n < dist (X (tick n p.1) ω) (X (tick (n+1) p.2) ω)}
  have hu (n : ℕ) (p) : P.real (E n p) ≤ bound n := by
    by_cases hd : dist (tick n p.1) (tick (n+1) p.2) ≤ 4 * step n
    · exact (measureReal_mono (s₁ := E n p) (fun _ hh => hh.2)).trans (increment h hd)
    · simp only [E,hd,false_and,Set.ofPred_false,measureReal_empty,bound]
      positivity
  have he := eventually_avoid (P := P) (E := fun n => {ω | ∃ p, ω ∈ E n p})
    (grid_bound_sum M) (fun n => Coupling.finite_union (hu n))
  filter_upwards [he] with ω hω
  filter_upwards [hω] with n hn
  intro s t hs ht hd
  refine le_of_not_gt fun he' => hn ?_
  exact ⟨(⟨_,index_lt hs n⟩,⟨_,index_lt ht (n+1)⟩),snap_pair hd,he'⟩

end GraphClustering.SearchLimit
end
