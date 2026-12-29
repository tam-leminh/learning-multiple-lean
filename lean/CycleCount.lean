module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Appendix P, Step 3 of Lean Lemma 22. Length counting, cancellation of the
pairing cost, and a geometric tail uniform up to logarithmic moment order. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Real Finset Filter
open scoped Topology
namespace GraphClustering.Cycle

/-- Ordered positive integer lengths with a common sum upper bound can be
encoded by their strictly increasing partial sums in {1,…,N}. -/
theorem positive_lengths_card_le {d N : ℕ} (S : Finset (Fin d → ℕ))
    (hp : ∀ f ∈ S, ∀ i, 0 < f i) (hs : ∀ f ∈ S, ∑ i, f i ≤ N) :
    S.card ≤ N.choose d := by
  let ends (f : Fin d → ℕ) (i : Fin d) := ∑ j ∈ Iic i, f j
  have hends (f : Fin d → ℕ) (i : Fin d) :
      ends f i = f i + ∑ j ∈ Iio i, f j := by
    have h : Iic i = insert i (Iio i) := by
      ext j
      simp only [mem_insert, mem_Iic, mem_Iio, le_iff_eq_or_lt]
    unfold ends
    rw [h, sum_insert (by simp)]
  have hm (f : Fin d → ℕ) (hf : f ∈ S) : StrictMono (ends f) := by
    intro i j hij
    have hsub : Iic i ⊆ Iio j := fun s h => mem_Iio.mpr ((mem_Iic.mp h).trans_lt hij)
    rw [hends f j]
    exact (sum_le_sum_of_subset hsub).trans_lt (lt_add_of_pos_left _ (hp f hf j))
  have hh : N.choose d = ((Icc 1 N).powersetCard d).card := by
    rw [card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
  rw [hh]
  apply card_le_card_of_injOn (fun f => univ.image (ends f))
  · intro f hf
    refine mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro y hy
      obtain ⟨i, _, rfl⟩ := mem_image.mp hy
      refine mem_Icc.mpr ⟨?_, (sum_le_sum_of_subset (subset_univ _)).trans (hs f hf)⟩
      rw [hends]
      exact (hp f hf i).trans_le (Nat.le_add_right _ _)
    rw [card_image_of_injective _ (hm f hf).injective, card_univ, Fintype.card_fin]
  intro f hf g hg he
  have hend : ends f = ends g := by
    apply ((hm f hf).range_inj_of_wellFoundedLT (hm g hg)).mp
    simpa using congrArg (fun t : Finset ℕ => (t : Set ℕ)) he
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hs' : ∑ j ∈ Iio i, f j = ∑ j ∈ Iio i, g j :=
      sum_congr rfl fun j hj => ih j (mem_Iio.mp hj)
    have he' := congrFun hend i
    rw [hends, hends, hs'] at he'
    exact Nat.add_right_cancel he'

/-- The binomial factor for the P+R lengths, including an empty feasible set. -/
theorem lengths_choose_le (b M d : ℕ) :
    ((2*b*M).choose d : ℝ) ≤ (2 * exp 1 * b * M / d)^d := by
  by_cases hd : d ≤ 2*b*M
  · calc
      _ ≤ ∑ i ∈ range (d+1), ((2*b*M).choose i : ℝ) :=
        single_le_sum (fun i _ => Nat.cast_nonneg _) (mem_range.mpr (Nat.lt_succ_self d))
      _ ≤ _ := (Real.sum_choose_le_exp_pow hd).trans_eq (by push_cast; ring)
  rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hd), Nat.cast_zero]
  positivity

/-- The pairing and orientation factor for 2P strings. -/
theorem oriented_pairing_bound (P : ℕ) :
    Nat.doubleFactorial (2*P - 1) * 2 ^ P ≤ (4*P) ^ P := by
  induction P with
  | zero => norm_num [Nat.doubleFactorial]
  | succ P ih =>
    rw [show 2*P.succ - 1 = 2*P+1 by omega, Nat.doubleFactorial_add_one, pow_succ, pow_succ]
    calc
      _ = (Nat.doubleFactorial (2*P - 1) * 2 ^ P) * ((2*P+1)*2) := by ring
      _ ≤ _ := Nat.mul_le_mul (ih.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)

/-- The denominator of the binomial estimate absorbs P^P. -/
theorem length_cancellation {P R : ℕ} (hP : 1 ≤ P) (hR : R ≤ 2*P) (b M : ℕ) :
    (P:ℝ)^P * ((2*b*M).choose (P+R) : ℝ) ≤
      ((2 * exp 1)^3)^P * (b:ℝ)^(P+R) * (M:ℝ)^(P+R) := by
  let d := P+R
  have hd : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by unfold d; omega)
  have h₁ : (P:ℝ)^P ≤ (d:ℝ)^d :=
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.le_add_right P R)) P).trans
      (pow_le_pow_right₀ hd (Nat.le_add_right P R))
  have h₂ : (2 * exp 1)^d ≤ ((2 * exp 1)^3)^P := by
    rw [← pow_mul]
    apply pow_le_pow_right₀ _ (by unfold d; omega)
    linarith only [Real.one_le_exp_iff.mpr (zero_le_one : (0:ℝ) ≤ 1)]
  have hdn : (d:ℝ) ≠ 0 := (zero_lt_one.trans_le hd).ne'
  calc
    _ ≤ (d:ℝ)^d * (2 * exp 1 * b * M / d)^d :=
      mul_le_mul h₁ (lengths_choose_le b M d) (by positivity) (by positivity)
    _ = (2 * exp 1)^d * (b:ℝ)^d * (M:ℝ)^d := by
      rw [← mul_pow, mul_div_cancel₀ _ hdn, mul_pow, mul_pow]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂
      (by positivity)) (by positivity)

theorem trace_power {P R b h : ℕ} (h₁ : 1 ≤ h) (hb : b ≤ h)
    (hbP : b ≤ 2*P) (hR : R ≤ 2*P) :
    (h:ℝ)^b * (b:ℝ)^(P+R) ≤ ((h:ℝ)^5)^P := by
  have hh : (1:ℝ) ≤ h := by exact_mod_cast h₁
  calc
    _ ≤ (h:ℝ)^b * (h:ℝ)^(P+R) := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _) (by positivity)
    _ ≤ _ := by
      rw [← pow_add, ← pow_mul]
      exact pow_le_pow_right₀ hh (by omega)

/-- The error parameter a of (55). -/
def cycleError (M n : ℕ) (L : ℝ) : ℝ := M * (n:ℝ)^(-(1:ℝ)/3) * L^2

private theorem scale_power {n M : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : cycleError M n L ≤ 1) (P R e : ℕ) :
    (M:ℝ)^(P+R) * (L^(2*R) * (n:ℝ)^(-((P:ℝ)+R)/3 - (e:ℝ)/12)) ≤
      (cycleError M n L)^P := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have he : (n:ℝ)^(-((P:ℝ)+R)/3 - (e:ℝ)/12) ≤ ((n:ℝ)^(-(1:ℝ)/3))^(P+R) := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hn'
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) e]
  have hl : L^(2*R) ≤ (L^2)^(P+R) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hL (by omega)
  calc
    _ ≤ (M:ℝ)^(P+R) * ((L^2)^(P+R) * ((n:ℝ)^(-(1:ℝ)/3))^(P+R)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hl he (by positivity) (by positivity)) (by positivity)
    _ = (cycleError M n L)^(P+R) := by unfold cycleError; simp only [mul_pow]; ring
    _ ≤ _ := pow_le_pow_of_le_one (by unfold cycleError; positivity) ha (Nat.le_add_right _ _)

/-- C packages the fixed exponential costs per string pair in Steps 2 and 3.
The explicit factor from the length sum is (2e)^3. -/
def countConstant (C : ℝ) : ℝ := (2 * exp 1)^3 * C

/-- Combine the counting factors with the individual majorant (62).
The excess e may take any nonnegative integer value. -/
theorem diagram_factor_bound {n M P R b h : ℕ} {C L : ℝ}
    (hn : 1 ≤ n) (hL : 1 ≤ L) (ha : cycleError M n L ≤ 1)
    (hC : 0 ≤ C) (hh : 1 ≤ h) (hb : b ≤ h) (hP : 1 ≤ P)
    (hbP : b ≤ 2*P) (hR : R ≤ 2*P) (e : ℕ) :
    (h:ℝ)^b * (C * P)^P * ((2*b*M).choose (P+R) : ℝ) *
      (L^(2*R) * (n:ℝ)^(-((P:ℝ)+R)/3 - (e:ℝ)/12)) ≤
        (countConstant C * (h:ℝ)^5 * cycleError M n L)^P := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  let S := L^(2*R) * (n:ℝ)^(-((P:ℝ)+R)/3 - (e:ℝ)/12)
  have hS : 0 ≤ S := by unfold S; positivity
  calc
    _ = C^P * (h:ℝ)^b * ((P:ℝ)^P * ((2*b*M).choose (P+R) : ℝ)) * S := by
      rw [mul_pow C]
      unfold S
      ring
    _ ≤ C^P * (h:ℝ)^b * (((2 * exp 1)^3)^P * (b:ℝ)^(P+R) * (M:ℝ)^(P+R)) * S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (length_cancellation hP hR b M) (by positivity)) hS
    _ = (countConstant C)^P * ((h:ℝ)^b * (b:ℝ)^(P+R)) * ((M:ℝ)^(P+R) * S) := by
      unfold countConstant
      rw [mul_pow _ C]
      ring
    _ ≤ (countConstant C)^P * ((h:ℝ)^5)^P * (cycleError M n L)^P :=
      mul_le_mul (mul_le_mul_of_nonneg_left (trace_power hh hb hbP hR)
        (by unfold countConstant; positivity)) (scale_power hn hL ha P R e)
        (by positivity) (by unfold countConstant; positivity)
    _ = _ := by rw [← mul_pow, ← mul_pow]

private theorem cubic_le (P : ℕ) : (2 * (P:ℝ) + 1)^3 ≤ (27:ℝ)^P := by
  have h : 2 * (P:ℝ) + 1 ≤ 3^P := by
    induction P with
    | zero => norm_num
    | succ P ih =>
      rw [pow_succ]
      push_cast
      linarith only [ih, Nat.cast_nonneg (α := ℝ) P]
  refine (pow_le_pow_left₀ (by positivity) h 3).trans_eq ?_
  rw [← pow_mul, mul_comm P, pow_mul]
  norm_num

/-- The P-th term of the first sum in (63). -/
def diagramTerm (x : ℝ) (P : ℕ) : ℝ := (2 * (P:ℝ) + 1)^3 * x^P

/-- The numerical inequality (63), with r = ⌈b₀/2⌉. -/
theorem diagram_series {x : ℝ} (hx : 0 ≤ x) (hs : 27 * x ≤ 1/2) (r : ℕ) :
    Summable (fun j => diagramTerm x (j+r)) ∧
    (∑' j, diagramTerm x (j+r)) ≤ 2 * (27*x)^r := by
  have hpt (j : ℕ) : diagramTerm x (j+r) ≤ (27*x)^r * (27*x)^j := by
    rw [← pow_add, add_comm r j, mul_pow]
    exact mul_le_mul_of_nonneg_right (cubic_le (j+r)) (by positivity)
  have hh := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 27*x)
    (by linarith only [hs])).mul_left ((27*x)^r)
  have hs' := Summable.of_nonneg_of_le (fun j => by unfold diagramTerm; positivity) hpt
    hh.summable
  refine ⟨hs', (hs'.tsum_le_tsum hpt hh.summable).trans (hh.tsum_eq.le.trans ?_)⟩
  rw [mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [inv_le_iff_one_le_mul₀ (by linarith only [hs])]
  linarith only [hs]

private theorem small_uniform {C C₀ : ℝ} {a : ℕ → ℝ} (hC : 0 ≤ C)
    (ha : Tendsto (fun n => a n * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ C₀ * log n → 0 ≤ a n →
      a n ≤ 1 ∧ 27 * (C * (h:ℝ)^5 * a n) ≤ 1/2 := by
  have ht := ha.const_mul (27 * (C+1) * C₀^5)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with n hn
  intro h hh hlog hnn
  have h₁ : (1:ℝ) ≤ (h:ℝ)^5 := one_le_pow₀ (by exact_mod_cast hh)
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hlog 5
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 27 * (C + 1) by positivity)) hnn
  rw [mul_pow] at h₃
  have h₄ : 27 * (C * (h:ℝ)^5 * a n) + 27 * (h:ℝ)^5 * a n ≤ 1/2 := by
    linarith only [h₃, hn]
  constructor
  · linarith only [h₄, mul_le_mul_of_nonneg_right h₁ hnn,
      show 0 ≤ C * (h:ℝ)^5 * a n by positivity]
  exact (le_add_of_nonneg_right (by positivity)).trans h₄

/-- Uniform (63) when the base a(log n)^5 tends to zero. Both h and the
minimum number of remaining traces may vary after choosing n. -/
theorem diagram_series_growing {C C₀ : ℝ} {a : ℕ → ℝ} (hC : 0 ≤ C)
    (ha : Tendsto (fun n => a n * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ h b₀ : ℕ, 1 ≤ h → (h:ℝ) ≤ C₀ * log n → 0 ≤ a n →
      Summable (fun j => diagramTerm (C * (h:ℝ)^5 * a n) (j+(b₀+1)/2)) ∧
      (∑' j, diagramTerm (C * (h:ℝ)^5 * a n) (j+(b₀+1)/2)) ≤
        2 * (27 * (C * (h:ℝ)^5 * a n))^((b₀+1)/2) := by
  filter_upwards [small_uniform (C₀ := C₀) hC ha] with n hn
  intro h b₀ hh hlog ha'
  exact diagram_series (by positivity) (hn h hh hlog ha').2 _

/-- A class is indexed by P and (b,R,ℓ), after cancelling the marked
starting positions with their reciprocal factors. Record the P+R lengths
of each term, counting each string pair once. -/
structure ResidualTerms (ι : Type*) where
  entries : ℕ → ℕ × ℕ × ℕ → Finset ι
  lengths : ∀ (P : ℕ) (t : ℕ × ℕ × ℕ), ι → Fin (P+t.2.1) → ℕ
  value : ι → ℝ

variable {ι : Type*} {n M h b₀ : ℕ} {K J L : ℝ}

/-- Local input to the count. K covers the type and cut choices per pair.
J is the constant in (62). No summability or aggregate estimate is assumed. -/
structure ResidualBounds (D : ResidualTerms ι) (n M h b₀ : ℕ) (K J L : ℝ) : Prop where
  indices : ∀ P t, (D.entries P t).Nonempty →
    b₀ ≤ t.1 ∧ t.1 ≤ h ∧ t.1 ≤ 2*P ∧ t.2.1 + 3*t.2.2 ≤ 2*P
  positive : ∀ P t, ∀ d ∈ D.entries P t, ∀ i, 0 < D.lengths P t d i
  total : ∀ P t, ∀ d ∈ D.entries P t, ∑ i, D.lengths P t d i ≤ 2*t.1*M
  count : ∀ P t v,
    (((D.entries P t).filter (fun d => D.lengths P t d = v)).card : ℝ) ≤
      (h.choose t.1 : ℝ) * K^P * (Nat.doubleFactorial (2*P-1) * 2^P : ℕ)
  individual : ∀ P t, ∀ d ∈ D.entries P t,
    |D.value d| ≤ J^P * (L^(2*t.2.1) *
      (n:ℝ)^(-((P:ℝ)+t.2.1)/3 - ((2*P-t.2.1-3*t.2.2:ℕ):ℝ)/12))

private theorem residual_card {D : ResidualTerms ι} (hd : ResidualBounds D n M h b₀ K J L)
    (hK : 0 ≤ K) (P : ℕ) (t : ℕ × ℕ × ℕ) :
    ((D.entries P t).card : ℝ) ≤
      (h:ℝ)^t.1 * (4*K*P)^P * ((2*t.1*M).choose (P+t.2.1) : ℝ) := by
  let S := (D.entries P t).image (D.lengths P t)
  have hs : S.card ≤ (2*t.1*M).choose (P+t.2.1) := by
    apply positive_lengths_card_le
    · intro f hf
      obtain ⟨d, hmem, rfl⟩ := mem_image.mp hf
      exact hd.positive P t d hmem
    intro f hf
    obtain ⟨d, hmem, rfl⟩ := mem_image.mp hf
    exact hd.total P t d hmem
  have hs' : (S.card : ℝ) ≤ ((2*t.1*M).choose (P+t.2.1) : ℝ) := by exact_mod_cast hs
  have hc := card_eq_sum_card_fiberwise (f := D.lengths P t) (s := D.entries P t) (t := S)
    (fun _ hx => mem_image_of_mem _ hx)
  have ht : (h.choose t.1 : ℝ) ≤ (h:ℝ)^t.1 := by exact_mod_cast Nat.choose_le_pow h t.1
  have ho : ((Nat.doubleFactorial (2*P-1)*2^P : ℕ):ℝ) ≤ (4*(P:ℝ))^P :=
    by exact_mod_cast oriented_pairing_bound P
  rw [hc, Nat.cast_sum]
  refine (sum_le_sum (fun v _ => hd.count P t v)).trans ?_
  rw [sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ)]
  refine mul_le_mul ?_ hs' (by positivity) (by positivity)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ K^P)) ho
    (by positivity) (by positivity)).trans_eq ?_
  simp only [mul_pow]
  ring

private theorem residual_class_bound {D : ResidualTerms ι}
    (hd : ResidualBounds D n M h b₀ K J L) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : cycleError M n L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hh : 1 ≤ h)
    (P : ℕ) (hP : 1 ≤ P) (t : ℕ × ℕ × ℕ) :
    ∑ d ∈ D.entries P t, |D.value d| ≤
      (countConstant (4*K*J) * (h:ℝ)^5 * cycleError M n L)^P := by
  rcases (D.entries P t).eq_empty_or_nonempty with h | hne
  · rw [h, sum_empty]
    unfold countConstant cycleError
    positivity
  obtain ⟨_, hbh, hbp, hrl⟩ := hd.indices P t hne
  have hR : t.2.1 ≤ 2*P := by omega
  let e := 2*P-t.2.1-3*t.2.2
  let U := L^(2*t.2.1) * (n:ℝ)^(-((P:ℝ)+t.2.1)/3 - (e:ℝ)/12)
  have hL' : 0 ≤ L := zero_le_one.trans hL
  have hU : 0 ≤ U := by unfold U; positivity
  refine (sum_le_sum (hd.individual P t)).trans ?_
  rw [sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (residual_card hd hK P t)
    (show 0 ≤ J^P * U by positivity)).trans ?_
  refine le_trans (le_of_eq ?_)
    (diagram_factor_bound hn hL ha (show 0 ≤ 4*K*J by positivity) hh hbh hP hbp hR e)
  unfold U
  simp only [mul_pow]
  ring

/-- Sum of absolute contributions over all classes with P pairs of strings. -/
def residualLevel (D : ResidualTerms ι) (P : ℕ) : ℝ :=
  ∑ t ∈ range (2*P+1) ×ˢ range (2*P+1) ×ˢ range (2*P+1),
    ∑ d ∈ D.entries P t, |D.value d|

private theorem residual_level_bound {D : ResidualTerms ι}
    (hd : ResidualBounds D n M h b₀ K J L) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : cycleError M n L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hh : 1 ≤ h)
    (P : ℕ) (hP : 1 ≤ P) :
    residualLevel D P ≤ diagramTerm (countConstant (4*K*J) * (h:ℝ)^5 * cycleError M n L) P := by
  refine (sum_le_sum (fun t _ => residual_class_bound hd hn hL ha hK hJ hh P hP t)).trans_eq ?_
  simp only [sum_const, card_product, card_range, nsmul_eq_mul, diagramTerm]
  push_cast
  ring

/-- The entire series of residual contributions is bounded by the tail
starting at ⌈b₀/2⌉. A label with fewer pairs cannot contain b₀ traces. -/
theorem residual_sum_bound {D : ResidualTerms ι}
    (hd : ResidualBounds D n M h b₀ K J L) (hn : 1 ≤ n) (hL : 1 ≤ L)
    (ha : cycleError M n L ≤ 1) (hK : 0 ≤ K) (hJ : 0 ≤ J) (hh : 1 ≤ h) (hb : 1 ≤ b₀)
    (hs : 27 * (countConstant (4*K*J) * (h:ℝ)^5 * cycleError M n L) ≤ 1/2) :
    Summable (residualLevel D) ∧
    (∑' P, residualLevel D P) ≤
      2 * (27 * (countConstant (4*K*J) * (h:ℝ)^5 * cycleError M n L))^((b₀+1)/2) := by
  let r := (b₀+1)/2
  have hr : 1 ≤ r := by unfold r; omega
  have hz : ∑ P ∈ range r, residualLevel D P = 0 := by
    apply sum_eq_zero
    intro P hP
    have hlt := mem_range.mp hP
    apply sum_eq_zero
    intro t _
    have h : D.entries P t = ∅ := by
      by_contra hne
      obtain ⟨hb', _, hbp, _⟩ := hd.indices P t (ne_empty_iff_nonempty.mp hne)
      unfold r at hlt
      omega
    rw [h, sum_empty]
  have hh₀ := diagram_series (by unfold countConstant cycleError; positivity) hs r
  have hpt (j : ℕ) := residual_level_bound hd hn hL ha hK hJ hh (j+r) (by omega)
  have hsum := Summable.of_nonneg_of_le (fun j => by
    unfold residualLevel
    exact sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) hpt hh₀.1
  have hfull := (summable_nat_add_iff r).mp hsum
  refine ⟨hfull, ?_⟩
  rw [← hfull.sum_add_tsum_nat_add r, hz, zero_add]
  exact (hsum.tsum_le_tsum hpt hh₀.1).trans hh₀.2

/-- The bound (63) for residual terms uniformly over h ≤ C₀ log n, with no
dependence on the cutoff b₀ in the constants. -/
theorem residual_sum_growing {C₀ : ℝ} {M : ℕ → ℕ} {L : ℕ → ℝ}
    (hK : 0 ≤ K) (hJ : 0 ≤ J)
    (ha : Tendsto (fun n => cycleError (M n) n (L n) * (log n)^5) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, ∀ h b₀ : ℕ, 1 ≤ h → (h:ℝ) ≤ C₀ * log n → 1 ≤ b₀ → 1 ≤ L n →
      ∀ {ι : Type*} (D : ResidualTerms ι), ResidualBounds D n (M n) h b₀ K J (L n) →
        Summable (residualLevel D) ∧ (∑' P, residualLevel D P) ≤
          2 * (27 * (countConstant (4*K*J) * (h:ℝ)^5 * cycleError (M n) n (L n)))^((b₀+1)/2) := by
  have hc : 0 ≤ countConstant (4*K*J) := by unfold countConstant; positivity
  filter_upwards [small_uniform (C₀ := C₀) hc ha, eventually_ge_atTop 1] with n hu hn
  intro h b₀ hh hlog hb hL ι D hd
  obtain ⟨ha', hs⟩ := hu h hh hlog (by unfold cycleError; positivity)
  exact residual_sum_bound hd hn hL ha' hK hJ hh hb hs

end GraphClustering.Cycle
end
