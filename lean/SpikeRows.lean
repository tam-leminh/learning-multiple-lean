module

public import SpikeExposure

/-! Deterministic row erasure and quadratic and linear forms for the Gaussian tails. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {q : E p} {b : E n} {X : Rect n p} {t r : ℝ}

def perpendicular (q : E p) := cut 1 (fun _ => q)

theorem perpendicular_apply (q : E p) (v : E p) :
    perpendicular q v = v - ⟪q,v⟫ • q := by simp [perpendicular,cut_apply]

theorem single_frame (hq : ‖q‖ = 1) : Frame 1 (fun _ => q) :=
  ⟨fun _ _ => hq,fun _ _ _ _ _ => by omega⟩

theorem omitRow_cont (b : E n) : Continuous (fun G : Rect n p => omitRow G b) :=
  continuous_id.sub ((rankOne ℝ b).continuous.comp
    (adjoint.continuous.clm_apply continuous_const))

theorem omitRow_other (X : Rect n p) {c : E n} (hbc : ⟪b,c⟫ = 0) :
    adjoint (omitRow X b) c = adjoint X c := by
  rw [omitRow,map_sub,adjoint_rankOne,sub_apply,rankOne_apply,hbc,zero_smul,sub_zero]

theorem omitRow_twice (X : Rect n p) (hb : ‖b‖ = 1) :
    omitRow (omitRow X b) b = omitRow X b := by
  have hz : adjoint (omitRow X b) b = 0 := by
    rw [omitRow,map_sub,adjoint_rankOne,sub_apply,rankOne_apply,
      real_inner_self_eq_norm_sq,hb,one_pow,one_smul,sub_self]
  rw [omitRow,hz,map_zero,sub_zero]

theorem left_measurable (t : ℝ) : Measurable (fun X : Rect n p => left X t) := by
  have hc : Continuous (fun X : Rect n p => t • (1 : Op n) - X.comp (adjoint X)) :=
    continuous_const.sub (continuous_id.clm_comp adjoint.continuous)
  exact minverse.comp hc.measurable

theorem right_measurable (t : ℝ) : Measurable (fun X : Rect n p => right X t) :=
  (left_measurable t).comp adjoint.continuous.measurable

theorem inner_op_unit (T : Op n) (hb : ‖b‖ = 1) : |⟪b,T b⟫| ≤ ‖T‖ := by
  refine (abs_real_inner_le_norm _ _).trans ?_
  simpa only [hb,one_mul,mul_one] using T.le_opNorm b

theorem tr_perpendicular (hq : ‖q‖ = 1) (U : Op p) :
    tr (squeeze U 1 (fun _ => q)) = tr U - ⟪q,U q⟫ := by
  have hp : perpendicular q * perpendicular q = perpendicular q := by
    ext1 x
    exact (single_frame hq).proj x
  change tr (perpendicular q * (U * perpendicular q)) = _
  rw [tr_mul_comm, mul_assoc,hp]
  have he : U * perpendicular q = U - rankOne ℝ (U q) q := by
    ext1 x
    rw [mul_eval,perpendicular_apply,map_sub,map_smul,sub_apply,rankOne_apply]
  rw [he,map_sub,tr_rank]

def rowOperator (q : E p) (t : ℝ) (X : Rect n p) :=
  squeeze (right X t) 1 (fun _ => q)

theorem rowOperator_measurable (q : E p) (t : ℝ) :
    Measurable (rowOperator (n := n) q t) :=
  measurable_const.mul ((right_measurable t).mul measurable_const)

theorem rowOperator_sym (q : E p) (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) :
    Probe.Sym (rowOperator q t X) :=
  squeeze_sym (right_sym hr hX) _ _

theorem rowOperator_norm (hq : ‖q‖ = 1) (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r) :
    ‖rowOperator q t X‖ ≤ r⁻¹ :=
  ((single_frame hq).squeeze_op _).trans (right_norm hr hX)

/-- Erasing one row and projecting off one direction change the unnormalized
trace by at most a fixed constant on the norm event. -/
theorem rowOperator_trace (hq : ‖q‖ = 1) (hr : 0 < r) (hX : ‖X‖^2 ≤ t-r)
    (hb : ‖b‖ = 1) :
    tr (right X t) ≤ tr (rowOperator q t (omitRow X b)) + (r⁻¹ + r⁻¹^2*‖X‖^2) := by
  have he := (abs_le.mp (trace_omitRow hr hX hb)).2
  have hq' := (abs_le.mp ((inner_op_unit _ hq).trans
    (right_norm hr (omitRow_sq hX hb)))).2
  rw [rowOperator,tr_perpendicular hq]
  linarith only [he,hq']

def rowLinear (q : E p) (t w : ℝ) (c : E n) (X : Rect n p) :=
  √(n:ℝ) • √w • perpendicular q (right X t (adjoint X c))

theorem rowLinear_measurable (q : E p) (t w : ℝ) (c : E n) :
    Measurable (rowLinear q t w c) :=
  (measurable_const (a := √(n:ℝ))).smul ((measurable_const (a := √w)).smul
    ((perpendicular q).continuous.measurable.comp
      (mapply (right_measurable t) (adjoint.continuous.clm_apply (continuous_const (y := c))).measurable)))

theorem rowLinear_norm {w : ℝ} (hq : ‖q‖ = 1) (hr : 0 < r)
    (hX : ‖X‖^2 ≤ t-r) (hb : ‖b‖ = 1) (hw : 0 ≤ w) :
    ‖rowLinear q t w b X‖^2 ≤ w * (r⁻¹^2 * ‖X‖^2) * n := by
  have hx : ‖adjoint X b‖ ≤ ‖X‖ := by
    simpa only [adjoint.norm_map,hb,mul_one] using (adjoint X).le_opNorm b
  have hy : ‖perpendicular q (right X t (adjoint X b))‖ ≤ r⁻¹ * ‖X‖ :=
    ((single_frame hq).contract _).trans (((right X t).le_opNorm _).trans
      (mul_le_mul (right_norm hr hX) hx (norm_nonneg _) (by positivity)))
  rw [rowLinear,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,
    sq_abs,sq_abs,Real.sq_sqrt hw,Real.sq_sqrt (by positivity),mul_comm (n:ℝ),← mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hy 2) hw) (by positivity)

namespace Spectrum

variable (d : Spectrum n) (s : ℝ) (q : E p) (G : Rect n p)

theorem projected_eval (x : E p) :
    d.projected s q G x = (√(n:ℝ))⁻¹ • d.J s (G (perpendicular q x)) := by
  rw [projected,weighted,smul_apply,comp_apply,sub_apply,rankOne_apply,
    perpendicular_apply,map_sub G,map_smul G]

theorem projected_norm (hq : ‖q‖ = 1) :
    ‖d.projected s q G‖ ≤ ‖d.weighted s G‖ := by
  refine opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  rw [d.projected_eval]
  exact ((d.weighted s G).le_opNorm (perpendicular q x)).trans
    (mul_le_mul_of_nonneg_left ((single_frame hq).contract x) (norm_nonneg _))

theorem projected_adj (i : Fin n) :
    adjoint (d.projected s q G) (d.b i) =
      (√(n:ℝ))⁻¹ • √(d.omega s i) • perpendicular q (adjoint G (d.b i)) := by
  apply ext_inner_right ℝ
  intro y
  rw [adjoint_inner_left,d.projected_eval,real_inner_smul_right,
    ← sym_inner (d.diag_J s).sym,d.diag_J s,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,perpendicular,cut_symm,adjoint_inner_left]

theorem projected_omit (i : Fin n) :
    d.projected s q (omitRow G (d.b i)) = omitRow (d.projected s q G) (d.b i) := by
  ext1 y
  rw [omitRow,omitRow,d.projected_eval,d.projected_adj,sub_apply,rankOne_apply,
    map_sub,map_smul,d.diag_J s,smul_sub,sub_apply,d.projected_eval,rankOne_apply,
    real_inner_smul_left,real_inner_smul_left,perpendicular,cut_symm]
  simp only [smul_smul]
  congr 2
  ring

def prior (i : Fin n) := omitRow (d.projected s q G) (d.b i)

theorem prior_cont (i : Fin n) : Continuous (fun G : Rect n p => d.prior s q G i) :=
  (omitRow_cont (d.b i)).comp (d.projected_cont s q)

theorem prior_erase (i : Fin n) :
    d.prior s q (omitRow G (d.b i)) i = d.prior s q G i := by
  rw [prior,d.projected_omit,omitRow_twice _ (d.b.orthonormal.norm_eq_one _)]
  rfl

theorem rowForm_eq (hs : 0 ≤ s) (hn : 0 < n) (i : Fin n) (t : ℝ) :
    rowForm (d.projected s q G) t (d.b i) * n =
    d.omega s i * ⟪adjoint G (d.b i),rowOperator q t (d.prior s q G i) (adjoint G (d.b i))⟫ := by
  rw [rowForm,d.projected_adj,rowOperator,squeeze_eval,← cut_symm]
  unfold perpendicular prior
  rw [map_smul,map_smul,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right]
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsq : (√(n:ℝ))⁻¹^2*(n:ℝ) = 1 := by
    rw [inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  have he (y : ℝ) : (√(n:ℝ))⁻¹*(√(d.omega s i)*((√(n:ℝ))⁻¹*(√(d.omega s i)*y)))*n =
      d.omega s i*y := by
    calc
      _ = ((√(n:ℝ))⁻¹^2*n)*((√(d.omega s i))^2*y) := by ring
      _ = _ := by rw [hsq,Real.sq_sqrt (d.omega_nonneg hs i),one_mul]
  exact he _

theorem rowLinear_eq {i j : Fin n} (hij : i ≠ j) (hr : 0 < r)
    (hX : ‖d.projected s q G‖^2 ≤ t-r) :
    ⟪d.b i,left (d.projected s q G) t (d.b j)⟫ * n =
      ⟪d.b i,left (d.projected s q G) t (d.b i)⟫ *
      ⟪rowLinear q t (d.omega s i) (d.b j) (d.prior s q G i),adjoint G (d.b i)⟫ := by
  have ho := d.b.orthonormal.inner_eq_zero hij
  rw [left_offdiag hr hX (d.b.orthonormal.norm_eq_one i) ho,d.projected_adj,
    rowLinear,prior,omitRow_other _ ho,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_left,perpendicular,cut_symm,
    real_inner_comm (adjoint G (d.b i))]
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos i)
  have hh : (√(n:ℝ))⁻¹*n = √n := by
    calc
      _ = (√(n:ℝ))⁻¹ * (√(n:ℝ) * √(n:ℝ)) := by rw [← sq,Real.sq_sqrt hn.le]
      _ = _ := inv_mul_cancel_left₀ (by positivity) _
  have he (x y : ℝ) : x*((√(n:ℝ))⁻¹*(√(d.omega s i)*y))*n =
      x*(√(n:ℝ)*(√(d.omega s i)*y)) := by
    linear_combination x * √(d.omega s i) * y * hh
  exact he _ _

end Spectrum

end GraphClustering.Spike
end
