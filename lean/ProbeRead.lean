module

public import ProbeMeasurable

/-! The two observations depend only on the residual subspaces. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


def leftSpace (i : ℕ) (s : Hist n p) := free i (W s)
def rightSpace (i : ℕ) (s : Hist n p) := free i (Q s)

theorem read_column (i : ℕ) (K : Op n) (X : Rect n p) :
    Read (Ready i) (leftSpace i) (rightSpace i) (fun s => Q s i) (column K X i) := by
  refine ⟨measurable_id.snd.fst.eval,
    mcolumn measurable_const measurable_const measurable_fst measurable_snd i,
    fun _ hs => hs.2.unit _ (Nat.lt_succ_self _),fun _ hs => hs.2.last,?_⟩
  intro s hs x y h
  have he : act i s (x + X (Q s i)) = act i s (y + X (Q s i)) := by
    simp only [act,leftP,map_smul,map_add,hs.1.invariant h]
  simp only [column,he]

theorem read_row (i : ℕ) (X : Rect n p) :
    Read (Middle i) (rightSpace (i+1)) (leftSpace i) (fun s => W s i) (row X i) := by
  refine ⟨measurable_id.fst.eval,mrow measurable_const measurable_fst measurable_snd i,
    fun _ hs => hs.1.unit _ (Nat.lt_succ_self _),fun _ hs => hs.1.last,?_⟩
  intro s hs x y h
  have he : respond i s (x + adjoint X (W s i)) = respond i s (y + adjoint X (W s i)) := by
    simp only [respond,rightP,map_smul,map_add,hs.2.invariant h]
  simp only [row,he]

theorem free_preserved (i : ℕ) (w : ℕ → E n) (x : E n) :
    free i (Function.update w i x) ⊆ free i w := by
  intro y hy k hk
  simpa only [Function.update_of_ne hk.ne] using hy k hk

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Ω → Hist n p} {Z : Ω → Rect n p}

def mid (K : Op n) (X : Rect n p) (i : ℕ) (s : Hist n p) (Z : Rect n p) :=
  column K X i s (Z (Q s i))

def pair (K : Op n) (X : Rect n p) (i : ℕ) (s : Hist n p) (Z : Rect n p) :=
  let t := mid K X i s Z
  row X i t (adjoint Z (W t i))

theorem Fresh.middle (h : Fresh μ Z H (Ready i) (leftSpace i) (rightSpace i))
    (hd : ∀ ω, Ready i (H ω)) (hi : i < n) (K : Op n) (X : Rect n p) :
    Fresh μ (fun ω => adjoint (Z ω)) (fun ω => mid K X i (H ω) (Z ω))
      (Middle i) (rightSpace (i+1)) (leftSpace i) := by
  apply Fresh.transpose
  apply h.next (read_column i K X) hd
  · exact fun _ hs _ => ready_column hs hi K X _
  · exact fun _ _ _ => free_preserved _ _ _
  · exact fun _ _ _ => free_succ _ _

theorem Fresh.after (h : Fresh μ Z H (Ready i) (leftSpace i) (rightSpace i))
    (hd : ∀ ω, Ready i (H ω)) (hi : i < n) (hj : i+1 < p) (K : Op n) (X : Rect n p) :
    Fresh μ Z (fun ω => pair K X i (H ω) (Z ω)) (Ready (i+1))
      (leftSpace (i+1)) (rightSpace (i+1)) := by
  have hm := h.middle hd hi K X
  have hm' : ∀ ω, Middle i (mid K X i (H ω) (Z ω)) :=
    fun ω => ready_column (hd ω) hi K X _
  have h' := hm.next (read_row i X) hm' (D' := Ready (i+1))
    (fun _ hs _ => middle_row hs hj X _)
    (A' := rightSpace (i+1)) (B' := leftSpace (i+1))
    (fun _ _ _ => free_preserved _ _ _) (fun _ _ _ => free_succ _ _)
  simpa only [pair,adjoint_adjoint] using h'.transpose

/-- Conditional law of one pair. The second integral uses the new left
direction, which can depend on the entire column query. -/
theorem Fresh.pair_law (h : Fresh μ Z H (Ready i) (leftSpace i) (rightSpace i))
    (hd : ∀ ω, Ready i (H ω)) (hi : i < n) (K : Op n) (X : Rect n p)
    (f : Hist n p → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ ω, f (pair K X i (H ω) (Z ω)) ∂μ) =
      ∫⁻ ω, ∫⁻ x, ∫⁻ y, f (row X i (column K X i (H ω) x) y)
        ∂stdGaussian (E p) ∂stdGaussian (E n) ∂μ := by
  have hm := h.middle hd hi K X
  have hm' : ∀ ω, Middle i (mid K X i (H ω) (Z ω)) :=
    fun ω => ready_column (hd ω) hi K X _
  refine (hm.query (read_row i X) hm' f hf).trans ?_
  have hh : Measurable (fun z : Hist n p × E p => f (row X i z.1 z.2)) :=
    hf.comp (read_row i X).readout
  exact h.query (read_column i K X) hd _ hh.lintegral_prod_right'

end GraphClustering.Probe
end
