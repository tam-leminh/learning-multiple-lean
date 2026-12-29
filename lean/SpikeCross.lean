module

public import SpikeRowTails
public import SpikeSign

/-! Off-diagonal control by sign invariance on the norm event. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


variable {L r s t δ u : ℝ} {q : E p} {d : Spectrum n} {a : E n} {G X : Rect n p}

theorem cross_eq (b : OrthonormalBasis (Fin n) ℝ (E n)) (x : E n) (R : Op n) :
    cross b x R = ∑ i, ∑ j, if i = j then 0
      else ⟪b i,x⟫ * ⟪b j,x⟫ * ⟪b i,R (b j)⟫ := by
  have h : ⟪x,R x⟫ = ∑ i, ∑ j, ⟪b i,x⟫ * ⟪b j,x⟫ * ⟪b i,R (b j)⟫ := by
    conv_lhs => rw [← b.sum_repr x,map_sum,sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left,inner_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul,real_inner_smul_right,b.repr_apply_apply,b.repr_apply_apply]
    ring
  rw [cross,h,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : ⟪b i,x⟫^2 * ⟪b i,R (b i)⟫ = ∑ j, if i = j then
      ⟪b i,x⟫ * ⟪b j,x⟫ * ⟪b i,R (b j)⟫ else 0 := by simp [sq]
  rw [hd,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split <;> simp

def truncated (b : OrthonormalBasis (Fin n) ℝ (E n))
    (t r u : ℝ) (X : Rect n p) (i j : Fin n) : ℝ :=
  let z := ⟪b i,left X t (b j)⟫
  if ‖X‖^2 ≤ t-r ∧ |z| ≤ u then z else 0

theorem truncated_eq (b : OrthonormalBasis (Fin n) ℝ (E n))
    (hX : ‖X‖^2 ≤ t-r) (he : EntryOK b t u X) {i j : Fin n} (hij : i ≠ j) :
    truncated b t r u X i j = ⟪b i,left X t (b j)⟫ := by
  simp [truncated,hX,he i j hij]

theorem truncated_le (b : OrthonormalBasis (Fin n) ℝ (E n))
    (t r : ℝ) (hu : 0 ≤ u) (X : Rect n p) (i j : Fin n) :
    |truncated b t r u X i j| ≤ u := by
  unfold truncated
  dsimp only
  split
  · exact ‹_ ∧ _›.2
  · rwa [abs_zero]

theorem truncated_measurable (b : OrthonormalBasis (Fin n) ℝ (E n))
    (t r u : ℝ) (i j : Fin n) : Measurable (fun X : Rect n p => truncated b t r u X i j) := by
  have hm : Measurable (fun X : Rect n p => ⟪b i,left X t (b j)⟫) :=
    inner_measurable measurable_const (mapply (left_measurable t) measurable_const)
  exact Measurable.ite ((measurableSet_le (measurable_id.norm.pow_const 2) measurable_const).inter
    (measurableSet_le (abs_measurable hm) measurable_const)) hm measurable_const

theorem truncated_flip (b : OrthonormalBasis (Fin n) ℝ (E n)) (hr : 0 < r)
    (i j k : Fin n) (X : Rect n p) (t u : ℝ) :
    truncated b t r u (flip (b i) X) j k =
      sgn i j * sgn i k * truncated b t r u X j k := by
  have hn := flip_norm (b.orthonormal.norm_eq_one i) X
  by_cases hx : ‖X‖^2 ≤ t-r
  · have hsg (l) : |sgn i l| = 1 := by unfold sgn; split <;> simp
    have he := flip_left b i j k hr hx
    simp only [truncated,hn,hx,he,abs_mul,hsg,one_mul,true_and]
    split <;> simp
  · simp [truncated,hn,hx]

theorem cross_flip_prob (d : Spectrum n) (s : ℝ) (q : E p) (t : ℝ)
    (hr : 0 < r) (hu : 0 ≤ u) (x : E n) {w : ℝ} (hw : 0 < w) :
    (iid n p).real {G | ‖d.projected s q G‖^2 ≤ t-r ∧ EntryOK d.b t u (d.projected s q G) ∧
      w < |cross d.b x (left (d.projected s q G) t)|} ≤ 2*u^2*(‖x‖^2)^2/w^2 := by
  let R := fun G : Rect n p => truncated d.b t r u (d.projected s q G)
  let y := fun i => ⟪d.b i,x⟫
  let f := fun i => flip (p := p) (d.b i)
  have hm (i j) : Measurable (fun G => R G i j) :=
    (truncated_measurable d.b t r u i j).comp (d.projected_cont s q).measurable
  have hf (i) : MeasurePreserving (f i) (iid n p) (iid n p) :=
    ⟨(flip_cont _).measurable,flip_law (d.b.orthonormal.norm_eq_one i)⟩
  have he (i G j k) : R (f i G) j k = sgn i j * sgn i k * R G j k := by
    unfold R f
    rw [flip_projected,truncated_flip d.b hr]
  have hb := sign_bound (iid n p) R y u hu hm
    (fun _ _ _ _ => truncated_le _ _ _ hu _ _ _) f hf he hw
  rw [← basis_energy d.b x]
  refine le_trans (measureReal_mono ?_) hb
  rintro G ⟨hX,he',hbad⟩
  rw [cross_eq] at hbad
  change w < |∑ i, ∑ j, if i = j then 0 else y i * y j * R G i j|
  convert hbad using 2
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · simp [hij]
  · simp [hij,R,y,truncated_eq d.b hX he' hij]

def signCost (L δ u : ℝ) := 2*u^2*(L^2*L)^2/δ^2

theorem signs_small (L δ : ℝ) {ε : ℝ} (he : 0 < ε) : ∃ u, 0 < u ∧ signCost L δ u ≤ ε := by
  have hc : Continuous (signCost L δ) := by unfold signCost; fun_prop
  have hp : signCost L δ 0 < ε := by simpa [signCost]
  have h : ∀ᶠ u in 𝓝[>] (0:ℝ), signCost L δ u < ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds hp)
  have hpos : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u := self_mem_nhdsWithin
  obtain ⟨u,hu,he'⟩ := (hpos.and h).exists
  exact ⟨u,hu,he'.le⟩

namespace Bounds

variable (h : Bounds L p d s a)
include h

theorem sign_term (hδ : 0 < δ) (u : ℝ) :
    2*u^2*(‖d.J s a‖^2)^2/(δ*n)^2 ≤ signCost L δ u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  have hl := h.pos
  have hw : ‖d.J s a‖^2 ≤ L^2*L*n := by
    rw [mul_assoc]
    refine (pow_le_pow_left₀ (norm_nonneg _) ((d.J s).le_opNorm a) 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h.J_le 2) h.shift (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ 2*u^2*(L^2*L*n)^2/(δ*n)^2 := by gcongr
    _ = _ := by
      unfold signCost
      field_simp

theorem cross_prob (hq : ‖q‖ = 1) (hr : 0 < r) (hδ : 0 < δ)
    (hu : 0 < u) (ht : t ≤ edgeBound L) (hk : linRisk L r (r*u) n) :
    (iid n p).real {G | ‖d.projected s q G‖^2 ≤ t-r ∧
      ¬ CrossOK d s t δ a (d.projected s q G)} ≤
      (n:ℝ)^2*(1/(n:ℝ)^4) + signCost L δ u := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.npos
  refine prob_union ?_ (h.entry_prob hq hr ht hk)
    ((cross_flip_prob d s q t hr hu.le (d.J s a) (mul_pos hδ hn)).trans (h.sign_term hδ u))
  rintro G ⟨hX,hc⟩
  by_cases he : EntryOK d.b t u (d.projected s q G)
  · exact Or.inr ⟨hX,he,lt_of_not_ge hc⟩
  exact Or.inl ⟨hX,he⟩

end Bounds

end GraphClustering.Spike
end
