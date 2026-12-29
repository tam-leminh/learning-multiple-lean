module

public import SpikeWeight

/-! A supporting line for the resolvent and the deterministic trace comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


/-- Bounds and two strictly positive gaps for the deterministic problem.
The vector a is the mean of the exposed Gaussian column before weighting. -/
structure Bounds (L : ℝ) (p : ℕ) (d : Spectrum n) (s : ℝ) (a : E n) : Prop where
  large : 1 ≤ L
  npos : 0 < n
  ppos : 0 < p
  aspect : (p:ℝ) ≤ L*n
  spos : 0 < s
  smax : s ≤ L
  smin : s⁻¹ ≤ L
  weight : ∀ i, d.c i ≤ L
  shift : ‖a‖^2 ≤ L*n
  slope : L⁻¹ ≤ (p:ℝ)/n/s - s*(tr (d.C^2)/n)
  gap : (p:ℝ)/n/s + L⁻¹ ≤ ⟪a,d.C a⟫ / n

def tangentCost (L : ℝ) := (1 + L*L)^2
def traceCost (L : ℝ) := L*(L+tangentCost L)
def entryCost (L : ℝ) := (traceCost L*(L+L*L^2)+tangentCost L)*L
def edgeBound (L : ℝ) := L*L+L+1
def vectorBound (L : ℝ) := L*(2+L)
def totalCost (L : ℝ) := 1 + entryCost L*(1+L) + 2*edgeBound L

structure Small (L δ : ℝ) : Prop where
  pos : 0 < δ
  le_one : δ ≤ 1
  cost : δ * totalCost L < L⁻¹

variable {L δ s : ℝ} {d : Spectrum n} {a : E n}

theorem tangentCost_nonneg (L : ℝ) : 0 ≤ tangentCost L := sq_nonneg _

theorem traceCost_nonneg (hL : 0 ≤ L) : 0 ≤ traceCost L :=
  mul_nonneg hL (add_nonneg hL (tangentCost_nonneg _))

theorem entryCost_nonneg (hL : 0 ≤ L) : 0 ≤ entryCost L := by
  unfold entryCost
  have := tangentCost_nonneg L
  have := traceCost_nonneg hL
  positivity

theorem small_exists (hL : 1 ≤ L) : ∃ δ, Small L δ := by
  have hl := zero_lt_one.trans_le hL
  have hp : 0 < totalCost L := by
    have := entryCost_nonneg hl.le
    unfold totalCost edgeBound
    positivity
  refine ⟨min 1 (L⁻¹/totalCost L/2),by positivity,min_le_left ..,?_⟩
  rw [← lt_div_iff₀ hp]
  exact lt_of_le_of_lt (min_le_right ..) (half_lt_self (by positivity))

/-- The scalar supporting-line inequality avoids locating the poles of any
sample Stieltjes transform. -/
theorem support_line {Q y : ℝ} (hy : 0 < y) (he : y*(1-Q) = 1) (u : ℝ) :
    2*u - u^2*(1-Q) ≤ y := by
  apply le_of_mul_le_mul_left _ hy
  nlinarith only [sq_nonneg (y-u),congrArg (fun z : ℝ => u^2*z) he]

theorem entry_tangent {c w m Q y : ℝ}
    (hd : 0 ≤ δ) (hs : 0 ≤ s) (hs' : s ≤ L)
    (hc : 0 ≤ c) (hc' : c ≤ L) (hw : w*(1+s*c) = c)
    (hy : 0 < y) (he : y*(1-Q) = 1) (hQ : w*m-δ ≤ Q) :
    1+s*c + (m-s)*(c+s*c^2) - δ*tangentCost L ≤ y := by
  have hsq : (1+s*c)^2 ≤ tangentCost L := by
    unfold tangentCost
    have := hs.trans hs'
    gcongr
  calc
    _ ≤ 1+s*c + (m-s)*(c+s*c^2) - δ*(1+s*c)^2 := by gcongr
    _ = 2*(1+s*c) - (1+s*c)^2*(1-(w*m-δ)) := by
      have h := congrArg (fun z : ℝ => m*(1+s*c)*z) hw
      linarith only [h]
    _ ≤ 2*(1+s*c) - (1+s*c)^2*(1-Q) := by gcongr
    _ ≤ _ := support_line hy he _

namespace Bounds

variable (h : Bounds L p d s a)
include h

theorem pos : 0 < L := zero_lt_one.trans_le h.large

theorem ratio : (p:ℝ)/n ≤ L :=
  (div_le_iff₀ (by exact_mod_cast h.npos : 0 < (n:ℝ))).mpr h.aspect

theorem edge_nonneg : 0 ≤ d.edge s p := by
  have := h.spos
  have := d.C_trace_nonneg
  unfold Spectrum.edge
  positivity

theorem edge_add {δ : ℝ} (hδ : δ ≤ 1) : d.edge s p + δ ≤ edgeBound L := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  have hs := h.spos
  have hl := h.pos
  have hc : tr d.C/n ≤ L := (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact d.C_trace_le h.weight)
  unfold Spectrum.edge edgeBound
  rw [div_eq_mul_inv _ s]
  exact add_le_add (add_le_add (mul_le_mul h.ratio h.smin (by positivity) hl.le) hc) hδ

theorem edge_sq (hδ : δ ≤ 1) : d.edge s p + δ ≤ (vectorBound L)^2 := by
  apply (h.edge_add hδ).trans
  unfold edgeBound vectorBound
  have hl := h.large
  nlinarith [sq_nonneg (L*(L+2)-1),mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ L+1 by linarith)]

theorem vector_large : 1 ≤ vectorBound L := by
  exact one_le_mul_of_one_le_of_one_le h.large (by linarith [h.large])

theorem J_le : ‖d.J s‖ ≤ L := d.J_norm h.spos.le h.large h.weight

theorem trace_lower {t m : ℝ} {r : Fin n → ℝ} (hδ : 0 < δ) (ht : t = d.edge s p + δ)
    (he : t*(∑ i, r i) = t*(m*n) + n - p)
    (hr : ∀ i, 1+s*d.c i + (m-s)*(d.c i+s*d.c i^2) - δ*tangentCost L ≤ t*r i) :
    s-δ*traceCost L ≤ m := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  have hsum := sum_le_sum (s := univ) (fun i _ => hr i)
  rw [sum_sub_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    sum_add_distrib,← mul_sum,← d.C_trace,← d.C_second,← mul_sum,he] at hsum
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hsum
  have hnorm : -δ*(s+tangentCost L) ≤
      (t-tr d.C/n-s*(tr (d.C^2)/n))*(m-s) := by
    have heq : t*((n:ℝ)*s) = p + tr d.C*s + δ*(n*s) := by
      rw [ht,Spectrum.edge]
      have := h.spos
      field_simp
    apply le_of_mul_le_mul_left _ hn
    conv_rhs => rw [← mul_assoc,mul_sub (n:ℝ),mul_sub (n:ℝ),mul_div_cancel₀ _ hn.ne',
      mul_left_comm (n:ℝ) s, mul_div_cancel₀ _ hn.ne']
    linarith only [hsum,heq]
  have hslope : L⁻¹ ≤ t-tr d.C/n-s*(tr (d.C^2)/n) := by
    rw [ht,Spectrum.edge]
    linarith only [h.slope,hδ]
  have hl := h.pos
  by_cases hm : s ≤ m
  · exact (sub_le_self s (mul_nonneg hδ.le (traceCost_nonneg hl.le))).trans hm
  have hh := hnorm.trans (mul_le_mul_of_nonpos_right hslope (sub_nonpos.mpr (lt_of_not_ge hm).le))
  have hmul := mul_le_mul_of_nonneg_left hh hl.le
  rw [← mul_assoc L (L⁻¹),mul_inv_cancel₀ hl.ne',one_mul] at hmul
  unfold traceCost
  nlinarith only [hmul,mul_le_mul_of_nonneg_left h.smax (show 0 ≤ δ*L by positivity)]

theorem entry_lower {m y : ℝ} (hδ : 0 < δ) (i : Fin n)
    (hm : s-δ*traceCost L ≤ m)
    (hy : 1+s*d.c i + (m-s)*(d.c i+s*d.c i^2) - δ*tangentCost L ≤ y) :
    d.c i - δ*entryCost L ≤ d.omega s i*y := by
  have hl := h.pos
  have hs := h.spos
  have hc := d.nonneg i
  have ht := traceCost_nonneg hl.le
  have hw := d.omega_nonneg hs.le i
  have hb : d.c i+s*d.c i^2 ≤ L+L*L^2 := by
    have := h.smax
    have := h.weight i
    gcongr
  let k := traceCost L*(L+L*L^2)+tangentCost L
  have hk : 0 ≤ k := by
    have := tangentCost_nonneg L
    unfold k
    positivity
  have hmin : 1+s*d.c i - δ*k ≤ y := by
    have h1 := mul_le_mul_of_nonneg_right (show -(δ*traceCost L) ≤ m-s by linarith)
      (show 0 ≤ d.c i+s*d.c i^2 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hb (show 0 ≤ δ*traceCost L by positivity)
    unfold k
    linarith only [h1,h2,hy]
  have h3 := mul_le_mul_of_nonneg_left hmin hw
  rw [mul_sub,d.omega_cancel hs.le] at h3
  have h4 := mul_le_mul_of_nonneg_right ((d.omega_le hs.le i).trans (h.weight i))
    (show 0 ≤ δ*k by positivity)
  change d.c i - δ*(k*L) ≤ _
  linarith only [h3,h4]

/-- Lower bound for the secular statistic from the diagonal part. -/
theorem secular_lower {t : ℝ} {r : Fin n → ℝ} {y : ℝ}
    (hδ : Small L δ) (ht : t = d.edge s p + δ)
    (hr : ∀ i, d.c i - δ*entryCost L ≤ d.omega s i*(t*r i))
    (hy : (∑ i, (1+⟪d.b i,a⟫^2)*d.omega s i*r i) - 2*δ*n ≤ y*n) :
    1 < y := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  have ht0 : 0 < t := by rw [ht]; exact add_pos_of_nonneg_of_pos h.edge_nonneg hδ.pos
  have hs : tr d.C + ⟪a,d.C a⟫ - (δ*entryCost L)*(n+‖a‖^2) ≤
      t*(∑ i, (1+⟪d.b i,a⟫^2)*d.omega s i*r i) := by
    rw [d.C_trace,d.C_form,← basis_energy d.b a,mul_sum]
    have hn' : (n:ℝ) = ∑ _ : Fin n, (1:ℝ) := by simp
    conv_lhs =>
      arg 2
      arg 2
      arg 1
      rw [hn']
    rw [← sum_add_distrib,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have h1 := mul_le_mul_of_nonneg_left (hr i) (show 0 ≤ 1+⟪d.b i,a⟫^2 by positivity)
    linarith only [h1]
  have hgap := (le_div_iff₀ hn).mp h.gap
  have heq : t*n = ((p:ℝ)/n/s)*n + tr d.C + δ*n := by
    rw [ht,Spectrum.edge,add_mul,add_mul,div_mul_cancel₀ _ hn.ne']
  have hloss := mul_le_mul_of_nonneg_left h.shift
    (mul_nonneg hδ.pos.le (entryCost_nonneg h.pos.le))
  have hdiff := mul_le_mul_of_nonneg_right (h.edge_add hδ.le_one)
    (show 0 ≤ 2*δ*n by have := hδ.pos; positivity)
  rw [← ht] at hdiff
  have hcost := mul_lt_mul_of_pos_right hδ.cost hn
  unfold totalCost at hcost
  by_contra! hf
  have hh := (mul_le_mul_of_nonneg_left hy ht0.le).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hf hn.le) ht0.le)
  linarith only [hs,hgap,heq,hloss,hdiff,hcost,hh]

end Bounds

end GraphClustering.Spike
end
