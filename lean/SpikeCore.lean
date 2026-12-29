module

public import SpikeTangent
public import SpikeProjected
public import SpikeResolvent

/-! From entrywise resolvent control to directional recovery, deterministically. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


/-- The off-diagonal contribution in the eigenbasis of the weight. -/
def cross (b : OrthonormalBasis (Fin n) ℝ (E n)) (x : E n) (R : Op n) : ℝ :=
  ⟪x,R x⟫ - ∑ i, ⟪b i,x⟫^2 * ⟪b i,R (b i)⟫

def rowForm (X : Rect n p) (t : ℝ) (b : E n) : ℝ :=
  ⟪adjoint X b,right (omitRow X b) t (adjoint X b)⟫

namespace Spectrum

variable (d : Spectrum n) (s : ℝ)

def column (z : E n) := (√(n:ℝ))⁻¹ • (d.J s z)

def sandwich (R : Op n) := d.J s * (R * d.J s)

theorem sandwich_form (R : Op n) (z : E n) :
    ⟪z,d.sandwich s R z⟫ = ⟪d.J s z,R (d.J s z)⟫ := by
  rw [sandwich,mul_eval,mul_eval,← sym_inner (d.diag_J s).sym]

theorem sandwich_sym {R : Op n} (h : Probe.Sym R) : Probe.Sym (d.sandwich s R) := by
  intro x y
  change ⟪d.sandwich s R x,y⟫ = ⟪x,d.sandwich s R y⟫
  rw [sandwich,mul_eval,mul_eval,mul_eval,mul_eval,sym_inner (d.diag_J s).sym,
    sym_inner h,sym_inner (d.diag_J s).sym]

theorem sandwich_norm (R : Op n) : ‖d.sandwich s R‖ ≤ ‖d.J s‖ * (‖R‖ * ‖d.J s‖) :=
  (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

theorem column_form (hn : 0 < n) (R : Op n) (z : E n) :
    ⟪d.column s z,R (d.column s z)⟫ * n = ⟪z,d.sandwich s R z⟫ := by
  rw [column,d.sandwich_form,map_smul,real_inner_smul_left,real_inner_smul_right,
    ← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity)]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  field_simp

theorem projected_shift (a : E n) {q : E p} (hq : ‖q‖ = 1) (G : Rect n p) :
    d.projected s q (G + rankOne ℝ a q) = d.projected s q G := by
  rw [projected,add_apply,rankOne_apply,real_inner_self_eq_norm_sq,hq,one_pow,
    one_smul,map_add,add_apply,add_sub_add_right_eq_sub]
  rfl

theorem weighted_shift (a : E n) {q : E p} (hq : ‖q‖ = 1) (G : Rect n p) :
    d.weighted s (G + rankOne ℝ a q) q = d.column s (G q + a) := by
  rw [weighted,smul_apply,comp_apply,add_apply,rankOne_apply,real_inner_self_eq_norm_sq,
    hq,one_pow,one_smul]
  rfl

theorem shifted_decomp (a : E n) {q : E p} (hq : ‖q‖ = 1) (G : Rect n p) :
    d.weighted s (G + rankOne ℝ a q) =
      d.projected s q G + rankOne ℝ (d.column s (G q + a)) q := by
  have h := d.projected_eq s q (G + rankOne ℝ a q)
  rw [d.projected_shift s a hq,d.weighted_shift s a hq] at h
  rw [h,sub_add_cancel]

end Spectrum

variable {L δ s : ℝ} {d : Spectrum n} {a g : E n} {X : Rect n p} {t : ℝ}

def DiagOK (d : Spectrum n) (s t δ : ℝ) (X : Rect n p) :=
  ∀ i, d.omega s i*(tr (right X t)/n) - δ ≤ rowForm X t (d.b i)

def CrossOK (d : Spectrum n) (s t δ : ℝ) (a : E n) (X : Rect n p) :=
  |cross d.b (d.J s a) (left X t)| ≤ δ*n

def ColumnOK (d : Spectrum n) (s t δ : ℝ) (a : E n) (X : Rect n p) (g : E n) :=
  let T := d.sandwich s (left X t)
  |⟪g+a,T (g+a)⟫ - tr T - ⟪a,T a⟫| ≤ δ*n

def Margin (L t δ : ℝ) (q : E p) (A : Rect n p) :=
  t < ‖A‖^2 ∧ ‖A - rankOne ℝ (A q) q‖^2 ≤ t-δ/2 ∧ ‖A q‖ ≤ vectorBound L

theorem margin_shift {q : E p} {v : E n}
    (hq : ‖q‖ = 1) (hXq : X q = 0) (hδ : 0 < δ) (hX : ‖X‖^2 ≤ t-δ/2)
    (hv : ‖v‖ ≤ vectorBound L) (he : 1 < ⟪v,left X t v⟫) :
    Margin L t δ q (X + rankOne ℝ v q) := by
  refine ⟨outlier (half_pos hδ) hX hq hXq he,?_⟩
  rw [add_apply,hXq,zero_add,rankOne_apply,real_inner_self_eq_norm_sq,hq,one_pow,one_smul,
    add_sub_cancel_right]
  exact ⟨hX,hv⟩

namespace Bounds

variable (h : Bounds L p d s a)
include h

theorem column_norm (hg : ‖g‖^2 ≤ 2*n) :
    ‖d.column s (g+a)‖ ≤ vectorBound L := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  have hl := h.large
  have hl' := h.pos
  have hg' : ‖g‖ ≤ 2*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn.le]
    linarith only [hg,hn]
  have ha : ‖a‖ ≤ L*√n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hn.le]
    exact h.shift.trans (mul_le_mul_of_nonneg_right (by nlinarith) hn.le)
  rw [Spectrum.column,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  calc
    _ ≤ ‖d.J s‖ * ‖g+a‖ := (d.J s).le_opNorm _
    _ ≤ L * (2*√n+L*√n) := mul_le_mul h.J_le
      ((norm_add_le g a).trans (add_le_add hg' ha)) (by positivity) hl'.le
    _ = _ := by unfold vectorBound; ring

theorem secular_sum (hc : CrossOK d s t δ a X) (hg : ColumnOK d s t δ a X g) :
    (∑ i, (1+⟪d.b i,a⟫^2)*d.omega s i*⟪d.b i,left X t (d.b i)⟫) - 2*δ*n ≤
      ⟪d.column s (g+a),left X t (d.column s (g+a))⟫ * n := by
  have ha := (abs_le.mp hc).1
  have hb := (abs_le.mp hg).1
  unfold cross at ha
  simp only [d.J_coordinate h.spos.le] at ha
  have hh : (∑ i, (1+⟪d.b i,a⟫^2)*d.omega s i*⟪d.b i,left X t (d.b i)⟫) =
      tr (d.sandwich s (left X t)) +
      ∑ i, d.omega s i*⟪d.b i,a⟫^2*⟪d.b i,left X t (d.b i)⟫ := by
    rw [Spectrum.sandwich,d.J_trace h.spos.le,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [hh,d.column_form s h.npos]
  rw [← d.sandwich_form] at ha
  linarith only [ha,hb]

theorem secular {t : ℝ}
    (hδ : Small L δ) (ht : t = d.edge s p + δ) (hX : ‖X‖^2 ≤ t-δ/2)
    (hr : DiagOK d s t δ X) (hc : CrossOK d s t δ a X) (hg : ColumnOK d s t δ a X g) :
    1 < ⟪d.column s (g+a),left X t (d.column s (g+a))⟫ := by
  have ht0 : 0 < t := ht.symm ▸ add_pos_of_nonneg_of_pos h.edge_nonneg hδ.pos
  have hh := half_pos hδ.pos
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  let m := tr (right X t)/n
  let r := fun i => ⟪d.b i,left X t (d.b i)⟫
  have he : t*(∑ i, r i) = t*(m*n) + n - p := by
    unfold m r
    rw [div_mul_cancel₀ _ hn.ne',← tr_basis,trace_eq hh hX]
  have hr' (i) : 1+s*d.c i + (m-s)*(d.c i+s*d.c i^2) - δ*tangentCost L ≤ t*r i :=
    entry_tangent hδ.pos.le h.spos.le h.smax (d.nonneg _) (h.weight _)
      (d.omega_cancel h.spos.le _) (mul_pos ht0 (left_pos hh hX (d.b.orthonormal.norm_eq_one i)))
      (left_diag hh hX (d.b.orthonormal.norm_eq_one i)) (hr i)
  have hm := h.trace_lower hδ.pos ht he hr'
  exact h.secular_lower hδ ht (fun i => h.entry_lower hδ.pos i hm (hr' i))
    (h.secular_sum hc hg)

theorem margin {q : E p} (hq : ‖q‖ = 1) (hXq : X q = 0)
    (hδ : Small L δ) (ht : t = d.edge s p + δ) (hX : ‖X‖^2 ≤ t-δ/2)
    (hr : DiagOK d s t δ X) (hc : CrossOK d s t δ a X) (hg : ColumnOK d s t δ a X g)
    (hgn : ‖g‖^2 ≤ 2*n) :
    Margin L t δ q (X + rankOne ℝ (d.column s (g+a)) q) :=
  margin_shift hq hXq hδ.pos hX (h.column_norm hgn) (h.secular hδ ht hX hr hc hg)

theorem overlap {q : E p} {A : Rect n p} {u : E p}
    (hδ : Small L δ) (ht : t = d.edge s p + δ) (hA : Margin L t δ q A)
    (hu : ‖u‖ = 1) (hmax : ‖A‖^2 - δ/2/2 ≤ ‖A u‖^2) :
    (δ/2)/(6*(vectorBound L)^2) ≤ |⟪u,q⟫| := by
  obtain ⟨ht',hX,hv⟩ := hA
  refine near_maximizer (half_pos hδ.pos) h.vector_large hX
    (ht.symm ▸ h.edge_sq hδ.le_one) hv hu ?_
  rw [sub_add_cancel]
  linarith only [ht',hmax]

end Bounds

end GraphClustering.Spike
end
