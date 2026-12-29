module

public import LoadFisherGram

/-! Finite Hellinger inequalities for marginalization and exceptional events. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

variable {ι : Type} [Fintype ι] {a b : ℝ}

def gap (x y : ℝ) : ℝ := (√x - √y)^2

theorem gap_pos (x y : ℝ) : 0 ≤ gap x y := sq_nonneg _

theorem gap_formula (ha : 0 ≤ a) (hb : 0 ≤ b) : gap a b = a + b - 2*√a*√b := by
  rw [gap,sub_sq,sq_sqrt ha,sq_sqrt hb]; ring

theorem gap_scale {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) : gap (c*a) (c*b) = c*gap a b := by
  rw [gap,gap,sqrt_mul hc,sqrt_mul hc,← mul_sub,mul_pow,sq_sqrt hc]

theorem gap_sum {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    gap (∑ i, x i) (∑ i, y i) ≤ ∑ i, gap (x i) (y i) := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => √(x i)) (fun i => √(y i))
  simp only [sq_sqrt (hx _),sq_sqrt (hy _)] at hcs
  have h1 := sum_nonneg (s := univ) fun i _ => hx i
  have h2 := sum_nonneg (s := univ) fun i _ => hy i
  have hd : ∑ i, √(x i) * √(y i) ≤ √(∑ i, x i) * √(∑ i, y i) := by
    rw [← sqrt_mul h1]
    exact (le_abs_self _).trans (by rw [← sqrt_sq_eq_abs]; exact sqrt_le_sqrt hcs)
  rw [gap_formula h1 h2]
  simp_rw [gap_formula (hx _) (hy _), mul_assoc, sum_sub_distrib,sum_add_distrib,← mul_sum]
  linarith only [hd]

theorem gap_add {x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    gap (a+x) (b+y) ≤ gap a b + gap x y := by
  have hs := gap_sum (x := fun i : Bool => if i then a else x)
    (y := fun i : Bool => if i then b else y)
    (fun i => by cases i <;> simp [ha,hx]) (fun i => by cases i <;> simp [hb,hy])
  simpa only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false] using hs

theorem gap_mix {w x y : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) :
    gap (∑ i, w i*x i) (∑ i, w i*y i) ≤ ∑ i, w i*gap (x i) (y i) := by
  simpa only [gap_scale (hw _)] using
    gap_sum (x := fun i => w i*x i) (y := fun i => w i*y i)
      (fun i => mul_nonneg (hw i) (hx i)) (fun i => mul_nonneg (hw i) (hy i))

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

theorem gap_integrable {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hf0 : ∀ z, 0 ≤ f z) (hg0 : ∀ z, 0 ≤ g z) : Integrable (fun z => gap (f z) (g z)) μ := by
  refine (hf.add hg).mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((hf.aestronglyMeasurable.aemeasurable.sqrt.sub
      hg.aestronglyMeasurable.aemeasurable.sqrt).pow_const 2).aestronglyMeasurable
  rw [Real.norm_eq_abs, abs_of_nonneg (gap_pos _ _),gap_formula (hf0 _) (hg0 _)]
  exact sub_le_self _ (by positivity)

variable {n ℓ : ℕ}

private theorem complement_prod (f : Fin n → ℝ) (hf : ∀ i, 0 ≤ f i) (hf' : ∀ i, f i ≤ 1)
    (s : Finset (Fin n)) : 1 - ∏ i ∈ s, f i ≤ ∑ i ∈ s, (1-f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    have hp : (∏ j ∈ s, f j) ≤ 1 := prod_le_one₀ (fun _ _ => hf _) (fun _ _ => hf' _)
    linarith only [ih,mul_nonneg (sub_nonneg.mpr (hf' i)) (sub_nonneg.mpr hp)]

private theorem gap_total {x y : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hx' : ∑ i, x i = 1) (hy' : ∑ i, y i = 1) :
    ∑ i, gap (x i) (y i) = 2*(1 - ∑ i, √(x i) * √(y i)) := by
  simp_rw [gap_formula (hx _) (hy _), mul_assoc, sum_sub_distrib,sum_add_distrib,← mul_sum,
    hx',hy']
  ring

theorem gap_weights {x y : Table n} (hx : ∀ i j, 0 ≤ x i j) (hy : ∀ i j, 0 ≤ y i j)
    (hx' : ∀ i, ∑ j, x i j = 1) (hy' : ∀ i, ∑ j, y i j = 1) :
    ∑ b, gap (weights x b) (weights y b) ≤ ∑ i, ∑ j, gap (x i j) (y i j) := by
  let f (i : Fin n) := ∑ j, √(x i j) * √(y i j)
  have hf (i : Fin n) : 0 ≤ f i := sum_nonneg fun _ _ => by positivity
  have hsum (i : Fin n) : ∑ j, gap (x i j) (y i j) = 2 * (1-f i) :=
    gap_total (hx i) (hy i) (hx' i) (hy' i)
  have hf' (i : Fin n) : f i ≤ 1 := by
    have hh : 0 ≤ ∑ j, gap (x i j) (y i j) := sum_nonneg fun _ _ => gap_pos _ _
    linarith only [hsum i,hh]
  have he : (∑ b, √(weights x b) * √(weights y b)) = ∏ i, f i := by
    unfold f
    rw [Fintype.prod_sum (κ := fun _ => Fin 3) (fun i j => √(x i j) * √(y i j))]
    refine sum_congr rfl fun b _ => ?_
    rw [weights,weights,sqrt_prod univ (fun i _ => hx i _),
      sqrt_prod univ (fun i _ => hy i _),prod_mul_distrib]
  rw [gap_total (weights_nonneg hx) (weights_nonneg hy) (weights_total hx')
    (weights_total hy'),he]
  simp_rw [hsum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (complement_prod f hf hf' univ) (by norm_num)

theorem gap_weight_bound {v w : Cell ℓ} (hv : ∀ i j, 0 ≤ v i j) (hw : ∀ i j, 0 ≤ w i j)
    (hv' : ∀ i, ∑ j, v i j = 1) (hw' : ∀ i, ∑ j, w i j = 1)
    {K d : ℝ} (h : ∀ i j, |√(v i j) - √(w i j)| ≤ K*|d|) (x : Types ℓ n) :
    ∑ b, gap (weights (array v x) b) (weights (array w x) b) ≤ n*(3*K^2)*d^2 := by
  refine (gap_weights (x := array v x) (y := array w x) (fun i => hv (x i))
    (fun i => hw (x i)) (fun i => hv' (x i)) (fun i => hw' (x i))).trans ?_
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin 3, (K*|d|)^2 := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      simpa only [sq_abs,gap,array] using pow_le_pow_left₀ (abs_nonneg _) (h (x i) j) 2
    _ = _ := by simp [mul_pow,sq_abs]; ring

end GraphClustering.LoadingPath
end
