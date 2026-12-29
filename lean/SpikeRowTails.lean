module

public import SpikeRows
public import SpikeGaussian

/-! Conditional Gaussian bounds for every erased row of the weighted matrix. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {L r s t δ u : ℝ} {q : E p} {d : Spectrum n} {a : E n} {G : Rect n p}

/-- In these two events the matrix has one row removed. Only the remaining
rows are used for the norm restriction and for the resolvent. -/
def quadBad (q : E p) (t r u : ℝ) (X : Rect n p) (g : E p) :=
  ‖X‖^2 ≤ t-r ∧ u*n < |⟪g,rowOperator q t X g⟫ - tr (rowOperator q t X)|

def linBad (q : E p) (t r u w : ℝ) (b : E n) (X : Rect n p) (g : E p) :=
  ‖X‖^2 ≤ t-r ∧ u*n < |⟪rowLinear q t w b X,g⟫|

def EntryOK (b : OrthonormalBasis (Fin n) ℝ (E n)) (t u : ℝ) (X : Rect n p) :=
  ∀ i j, i ≠ j → |⟪b i,left X t (b j)⟫| ≤ u

theorem inner_measurable {Ω : Type} [MeasurableSpace Ω] {x y : Ω → E p}
    (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun ω => ⟪x ω,y ω⟫) :=
  (continuous_fst.inner continuous_snd).measurable.comp (hx.prodMk hy)

theorem abs_measurable {Ω : Type} [MeasurableSpace Ω] {x : Ω → ℝ}
    (hx : Measurable x) : Measurable (fun ω => |x ω|) := by
  simpa only [Real.norm_eq_abs] using hx.norm

theorem quadBad_measurable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Rect n p}
    {g : Ω → E p} (q : E p) (t r u : ℝ) (hX : Measurable X) (hg : Measurable g) :
    MeasurableSet {ω | quadBad q t r u (X ω) (g ω)} := by
  have hT := (rowOperator_measurable q t).comp hX
  have he := (inner_measurable hg (mapply hT hg)).sub ((tr_continuous (I := Fin p)).measurable.comp hT)
  exact (measurableSet_le (hX.norm.pow_const 2) measurable_const).inter
    (measurableSet_lt measurable_const (abs_measurable he))

theorem linBad_measurable {Ω : Type} [MeasurableSpace Ω] {X : Ω → Rect n p}
    {g : Ω → E p} (q : E p) (t r u w : ℝ) (b : E n) (hX : Measurable X) (hg : Measurable g) :
    MeasurableSet {ω | linBad q t r u w b (X ω) (g ω)} := by
  have hl := (rowLinear_measurable q t w b).comp hX
  exact (measurableSet_le (hX.norm.pow_const 2) measurable_const).inter
    (measurableSet_lt measurable_const (abs_measurable (inner_measurable hl hg)))

def rowScale (L r : ℝ) := L+r⁻¹+L*(r⁻¹^2*edgeBound L)

theorem rowScale_bounds (hl : 0 ≤ L) (hr : 0 < r) :
    L ≤ rowScale L r ∧ r⁻¹ ≤ rowScale L r ∧ L*(r⁻¹^2*edgeBound L) ≤ rowScale L r := by
  have : 0 ≤ L*(r⁻¹^2*edgeBound L) := by unfold edgeBound; positivity
  have := inv_pos.mpr hr
  unfold rowScale
  constructor
  · linarith
  constructor <;> linarith

def quadRisk (L r u : ℝ) (n : ℕ) :=
  ∀ p : ℕ, (p:ℝ) ≤ L*n → ∀ q : E p, ‖q‖ = 1 → ∀ (t : ℝ) (X : Rect n p),
    (stdGaussian (E p)).real {g | quadBad q t r u X g} ≤ 1/(n:ℝ)^4

def linRisk (L r u : ℝ) (n : ℕ) :=
  ∀ p : ℕ, (p:ℝ) ≤ L*n → ∀ q : E p, ‖q‖ = 1 → ∀ (t w : ℝ), t ≤ edgeBound L →
    0 ≤ w → w ≤ L → ∀ b : E n, ‖b‖ = 1 → ∀ X : Rect n p,
    (stdGaussian (E p)).real {g | linBad q t r u w b X g} ≤ 1/(n:ℝ)^4

theorem quad_risk (hL : 1 ≤ L) (hr : 0 < r) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, quadRisk L r u n := by
  obtain ⟨hl,hi,_⟩ := rowScale_bounds (zero_le_one.trans hL) hr
  filter_upwards [gaussian_quadratic_tail (hL.trans hl) hu] with n hn
  intro p hp q hq t X
  by_cases hx : ‖X‖^2 ≤ t-r
  · have h := hn p (hp.trans (mul_le_mul_of_nonneg_right hl (by positivity)))
      (rowOperator q t X) 0 (rowOperator_sym q hr hx) ((rowOperator_norm hq hr hx).trans hi)
      (by rw [norm_zero,zero_pow (by decide)]; exact mul_nonneg (zero_le_one.trans (hL.trans hl)) (by positivity))
    simpa only [quadBad,hx,true_and,inner_zero_left,add_zero] using h
  · simp only [quadBad,hx,false_and,Set.ofPred_false,measureReal_empty]
    positivity

theorem lin_risk (hL : 1 ≤ L) (hr : 0 < r) (hu : 0 < u) :
    ∀ᶠ n : ℕ in atTop, linRisk L r u n := by
  obtain ⟨hl,_,he⟩ := rowScale_bounds (zero_le_one.trans hL) hr
  filter_upwards [gaussian_linear_tail (hL.trans hl) hu] with n hn
  intro p hp q hq t w ht hw hw' b hb X
  by_cases hx : ‖X‖^2 ≤ t-r
  · have hh : ‖X‖^2 ≤ edgeBound L := hx.trans (by linarith)
    have hm := (rowLinear_norm hq hr hx hb hw).trans
      (mul_le_mul_of_nonneg_right ((mul_le_mul hw'
        (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) (by positivity) (hw.trans hw')).trans he)
        (show 0 ≤ (n:ℝ) by positivity))
    have h := hn p (hp.trans (mul_le_mul_of_nonneg_right hl (by positivity))) _ hm
    simpa only [linBad,hx,true_and] using h
  · simp only [linBad,hx,false_and,Set.ofPred_false,measureReal_empty]
    positivity

namespace Bounds

variable (h : Bounds L p d s a)
include h

theorem quad_single (hq : ‖q‖ = 1) (hqk : quadRisk L r u n)
    (i : Fin n) (t : ℝ) :
    (iid n p).real {G | quadBad q t r u (d.prior s q G i) (adjoint G (d.b i))} ≤
      1/(n:ℝ)^4 := by
  let A := {v : Rect n p × E p | quadBad q t r u (d.prior s q v.1 i) v.2}
  refine expose_row (A := A) (d.b.orthonormal.norm_eq_one i)
    (quadBad_measurable q t r u ((d.prior_cont s q i).measurable.comp measurable_fst) measurable_snd)
    ?_ (by positivity) (fun G => hqk p h.aspect q hq t (d.prior s q G i))
  intro G x
  simp only [A,Set.mem_ofPred_eq,d.prior_erase]

theorem lin_single (hq : ‖q‖ = 1) (hlk : linRisk L r u n)
    (i j : Fin n) (ht : t ≤ edgeBound L) :
    (iid n p).real {G | linBad q t r u (d.omega s i) (d.b j)
      (d.prior s q G i) (adjoint G (d.b i))} ≤ 1/(n:ℝ)^4 := by
  let A := {v : Rect n p × E p | linBad q t r u (d.omega s i) (d.b j) (d.prior s q v.1 i) v.2}
  refine expose_row (A := A) (d.b.orthonormal.norm_eq_one i)
    (linBad_measurable q t r u (d.omega s i) (d.b j)
      ((d.prior_cont s q i).measurable.comp measurable_fst) measurable_snd)
    ?_ (by positivity) (fun G => hlk p h.aspect q hq t (d.omega s i) ht (d.omega_nonneg h.spos.le i)
      ((d.omega_le h.spos.le i).trans (h.weight i)) (d.b j) (d.b.orthonormal.norm_eq_one j) (d.prior s q G i))
  intro G x
  simp only [A,Set.mem_ofPred_eq,d.prior_erase]

end Bounds

end GraphClustering.Spike
end


@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {L r s t δ u : ℝ} {q : E p} {d : Spectrum n} {a : E n} {G : Rect n p}

def eraseCost (L r : ℝ) := r⁻¹ + r⁻¹^2*edgeBound L

theorem erase_small (hL : 1 ≤ L) (hδ : 0 < δ) (r : ℝ) :
    ∀ᶠ n : ℕ in atTop, eraseCost L r ≤ δ/(2*L)*n := by
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < δ/(2*L) := by positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (eraseCost L r / (δ/(2*L))))] with n hn
  exact (div_le_iff₀ hp).mp hn |>.trans_eq (mul_comm ..)

namespace Bounds

variable (h : Bounds L p d s a)
include h

theorem diag_one (hq : ‖q‖ = 1) (hr : 0 < r) (hδ : 0 < δ) (ht : t ≤ edgeBound L)
    (hn : eraseCost L r ≤ δ/(2*L)*n)
    (hX : ‖d.projected s q G‖^2 ≤ t-r) (i : Fin n)
    (hg : ¬ quadBad q t r (δ/(2*L)) (d.prior s q G i) (adjoint G (d.b i))) :
    d.omega s i * (tr (right (d.projected s q G) t) / n) - δ ≤
      rowForm (d.projected s q G) t (d.b i) := by
  let X := d.projected s q G
  let T := rowOperator q t (d.prior s q G i)
  let g := adjoint G (d.b i)
  have hm : |⟪g,T g⟫ - tr T| ≤ δ/(2*L)*n :=
    le_of_not_gt (fun hh => hg ⟨omitRow_sq hX (d.b.orthonormal.norm_eq_one i),hh⟩)
  have hh : tr (right X t) ≤ tr T + δ/(2*L)*n := by
    refine (rowOperator_trace hq hr hX (d.b.orthonormal.norm_eq_one i)).trans ?_
    refine add_le_add le_rfl ?_
    refine le_trans ?_ hn
    unfold eraseCost
    have : ‖d.projected s q G‖^2 ≤ edgeBound L := hX.trans (by linarith)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left this (sq_nonneg _))
  have hl := h.pos
  have hw := d.omega_nonneg h.spos.le i
  have hw' := (d.omega_le h.spos.le i).trans (h.weight i)
  have hsize : (d.omega s i)*(2*(δ/(2*L)*n)) ≤ δ*n := by
    refine (mul_le_mul_of_nonneg_right hw' (by positivity)).trans_eq ?_
    field_simp
  have hu : tr (right X t) ≤ ⟪g,T g⟫ + 2*(δ/(2*L)*n) := by
    linarith only [hh,(abs_le.mp hm).1]
  have hp : 0 < (n:ℝ) := by exact_mod_cast h.npos
  apply le_of_mul_le_mul_right _ hp
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hp.ne',d.rowForm_eq s q G h.spos.le h.npos]
  change d.omega s i * tr (right X t) - δ*n ≤ d.omega s i * ⟪g,T g⟫
  linarith only [mul_le_mul_of_nonneg_left hu hw,hsize]

theorem entry_one (hr : 0 < r) (hX : ‖d.projected s q G‖^2 ≤ t-r)
    {i j : Fin n} (hij : i ≠ j)
    (hg : ¬ linBad q t r (r*u) (d.omega s i) (d.b j) (d.prior s q G i) (adjoint G (d.b i))) :
    |⟪d.b i,left (d.projected s q G) t (d.b j)⟫| ≤ u := by
  have hm : |⟪rowLinear q t (d.omega s i) (d.b j) (d.prior s q G i),adjoint G (d.b i)⟫| ≤ r*u*n :=
    le_of_not_gt (fun hh => hg ⟨omitRow_sq hX (d.b.orthonormal.norm_eq_one i),hh⟩)
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  apply le_of_mul_le_mul_right _ hn
  rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,d.rowLinear_eq s q G hij hr hX,abs_mul]
  have hd := (inner_op_unit _ (d.b.orthonormal.norm_eq_one i)).trans (left_norm hr hX)
  refine (mul_le_mul hd hm (abs_nonneg _) (by positivity)).trans_eq ?_
  field_simp

theorem diag_prob (hq : ‖q‖ = 1) (hr : 0 < r) (hδ : 0 < δ) (ht : t ≤ edgeBound L)
    (hn : eraseCost L r ≤ δ/(2*L)*n) (hk : quadRisk L r (δ/(2*L)) n) :
    (iid n p).real {G | ‖d.projected s q G‖^2 ≤ t-r ∧ ¬ DiagOK d s t δ (d.projected s q G)} ≤
      n*(1/(n:ℝ)^4) := by
  let A := fun i : Fin n =>
    {G : Rect n p | quadBad q t r (δ/(2*L)) (d.prior s q G i) (adjoint G (d.b i))}
  refine le_trans (prob_finite (A := A) ?_ (fun i => h.quad_single hq hk i t)) (by simp)
  rintro G ⟨hX,hbad⟩
  by_contra! hf
  exact hbad (fun i => h.diag_one hq hr hδ ht hn hX i (hf i))

theorem entry_prob (hq : ‖q‖ = 1) (hr : 0 < r) (ht : t ≤ edgeBound L)
    (hk : linRisk L r (r*u) n) :
    (iid n p).real {G | ‖d.projected s q G‖^2 ≤ t-r ∧ ¬ EntryOK d.b t u (d.projected s q G)} ≤
      (n:ℝ)^2*(1/(n:ℝ)^4) := by
  let A := fun ij : Fin n × Fin n => {G : Rect n p | linBad q t r (r*u) (d.omega s ij.1)
    (d.b ij.2) (d.prior s q G ij.1) (adjoint G (d.b ij.1))}
  refine le_trans (prob_finite (A := A) ?_ (fun ij => h.lin_single hq hk ij.1 ij.2 ht)) ?_
  · rintro G ⟨hX,hbad⟩
    by_contra! hf
    exact hbad (fun i j hij => h.entry_one hr hX hij (hf (i,j)))
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq,le_refl]

end Bounds

end GraphClustering.Spike
end
