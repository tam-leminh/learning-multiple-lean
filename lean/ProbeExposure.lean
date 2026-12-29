module

public import ProbeRead

/-! Adaptive exposure through the full query horizon, (92) in Appendix S.
The observable algorithm has no access to the decomposition of its input. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


/-- Input M is the observed matrix. -/
def run (K : Op n) (M : Rect n p) (e : E p) : ℕ → Hist n p
  | 0 => initial e
  | i+1 => row M i (column K M i (run K M e i) 0) 0

theorem shifted_step (K : Op n) (X Z : Rect n p) (e : E p) (i : ℕ) :
    run K (Z + X) e (i+1) = pair K X i (run K (Z + X) e i) Z := by
  simp only [run, pair,mid,row,column,add_apply,zero_add,map_add]

theorem run_ready (K : Op n) (M : Rect n p) {e : E p} (he : ‖e‖ = 1) (hi : i ≤ n)
    (hj : i < p) : Ready i (run K M e i) := by
  induction i with
  | zero => exact ready_zero he
  | succ i ih =>
    rw [run]
    exact middle_row (ready_column (ih (by omega) (by omega)) (by omega) _ _ _) hj _ _

theorem mrun {Ω : Type} [MeasurableSpace Ω] {K : Ω → Op n} {M : Ω → Rect n p}
    {e : Ω → E p} (hK : Measurable K) (hM : Measurable M) (he : Measurable e) (i : ℕ) :
    Measurable (fun ω => run (K ω) (M ω) (e ω) i) := by
  induction i with
  | zero =>
    exact measurable_const.prodMk
      ((mupdate measurable_const he 0).prodMk (measurable_const.prodMk measurable_const))
  | succ i ih =>
    simp only [run]
    exact mrow hM (mcolumn hK hM ih measurable_const i) measurable_const i

theorem fresh_run (K : Op n) (X : Rect n p) {e : E p} (he : ‖e‖ = 1)
    (hi : i ≤ n) (hj : i < p) :
    Fresh (noise (Fin n) (Fin p)) id (fun Z => run K (Z + X) e i)
      (Ready i) (leftSpace i) (rightSpace i) := by
  induction i with
  | zero => exact fresh_start _
  | succ i ih =>
    simp only [shifted_step]
    exact (ih (by omega) (by omega)).after
      (fun _ => run_ready _ _ he (by omega) (by omega)) (by omega) hj K X

def draw (K : Op n) (X : Rect n p) (i : ℕ) (s : Hist n p) (x : E n) (y : E p) :=
  row X i (column K X i s x) y

theorem draw_ready (K : Op n) (X : Rect n p) {s : Hist n p} (hs : Ready i s)
    (hi : i < n) (hj : i+1 < p) (x : E n) (y : E p) :
    Ready (i+1) (draw K X i s x y) :=
  middle_row (ready_column hs hi K X x) hj X y

theorem expose (K : Op n) (X : Rect n p) {e : E p} (he : ‖e‖ = 1)
    (hi : i < n) (hj : i < p) (f : Hist n p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ Z, f (run K (Z+X) e (i+1)) ∂noise (Fin n) (Fin p)) =
      ∫⁻ Z, ∫⁻ x, ∫⁻ y, f (draw K X i (run K (Z+X) e i) x y)
        ∂stdGaussian (E p) ∂stdGaussian (E n) ∂noise (Fin n) (Fin p) := by
  simp only [shifted_step]
  exact (fresh_run K X he hi.le hj).pair_law (fun _ => run_ready _ _ he hi.le hj) hi K X f hf

theorem mdraw {Ω : Type} [MeasurableSpace Ω] {K : Ω → Op n} {X : Ω → Rect n p}
    {s : Ω → Hist n p} {x : Ω → E n} {y : Ω → E p} (hK : Measurable K)
    (hX : Measurable X) (hs : Measurable s) (hx : Measurable x) (hy : Measurable y)
    (i : ℕ) : Measurable (fun ω => draw (K ω) (X ω) i (s ω) (x ω) (y ω)) :=
  mrow hX (mcolumn hK hX hs hx i) hy i

def average (K : Op n) (X : Rect n p) (i : ℕ) (f : Hist n p → ℝ≥0∞) (s : Hist n p) :=
  ∫⁻ x, ∫⁻ y, f (draw K X i s x y) ∂stdGaussian (E p) ∂stdGaussian (E n)

theorem maverage (K : Op n) (X : Rect n p) (i : ℕ) {f : Hist n p → ℝ≥0∞}
    (hf : Measurable f) : Measurable (average K X i f) := by
  have h : Measurable (fun z : (Hist n p × E n) × E p => f (draw K X i z.1.1 z.1.2 z.2)) :=
    hf.comp (mdraw measurable_const measurable_const measurable_fst.fst measurable_fst.snd
      measurable_snd i)
  exact (h.lintegral_prod_right' (ν := stdGaussian (E p))).lintegral_prod_right'

theorem expose_random (K : Op n) (X : Rect n p) (ρ : Measure (E p))
    (he : ∀ᵐ e ∂ρ, ‖e‖ = 1) (hi : i < n) (hj : i < p)
    (f : Hist n p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f (run K (z.2+X) z.1 (i+1)) ∂ρ.prod (noise (Fin n) (Fin p))) =
      ∫⁻ z, average K X i f (run K (z.2+X) z.1 i) ∂ρ.prod (noise (Fin n) (Fin p)) := by
  have hm (k) : Measurable (fun z : E p × Rect n p => run K (z.2+X) z.1 k) :=
    mrun measurable_const (measurable_snd.add measurable_const) measurable_fst k
  have hf' : Measurable (fun z : E p × Rect n p => f (run K (z.2+X) z.1 (i+1))) :=
    hf.comp (hm _)
  have hg' : Measurable (fun z : E p × Rect n p => average K X i f (run K (z.2+X) z.1 i)) :=
    (maverage K X i hf).comp (hm _)
  rw [lintegral_prod _ hf'.aemeasurable, lintegral_prod _ hg'.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [he] with e he'
  exact expose K X he' hi hj f hf

end GraphClustering.Probe
end
