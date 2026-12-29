module

public import Lemma26

/-! Observable test and uniform two-regime guarantee for one trial in Appendix M. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

/-- The visible design parameters are chosen before the sample and the population. -/
structure Params where
  D : ℝ
  β : ℝ
  b : ℝ

def steps (t : Params) (n : ℕ) (r : ℝ) : ℕ := ⌊t.β*n*r^2⌋₊

def width (r : ℝ) : ℕ := ⌊1/(10*r)⌋₊

def block (r : ℝ) (j : ℕ) : Finset ℕ := Ico (j * width r) ((j+1) * width r)

def start (x : E p) : E p := Probe.normalize 0 0 x

def accepts (t : Params) (r : ℝ) (H : Op n) (x : E p) (M : Rect n p) : Prop :=
  ∃ j ∈ range (steps t n r / width r),
    width r * t.b^2 * r^2 / 10 <
      statistic (clip r t.D H) (block r j) (start x) M

def far (r s : ℝ) : Prop := s ≤ 1-r
def near (r s : ℝ) : Prop := 1 + 2*r/5 ≤ s ∧ s ≤ 1 + 3*r/5

/-- The first component is an unnormalized standard Gaussian. -/
def law (n p : ℕ) := (stdGaussian (E p)).prod (Probe.noise (Fin n) (Fin p))

def miss (t : Params) (r : ℝ) (a : Spike n p) (H : Op n) : Set (Sample n p) :=
  {z | (far r (a.rate H) ∧ accepts t r H z.1 (z.2 + a.mat)) ∨
       (near r (a.rate H) ∧ ¬ accepts t r H z.1 (z.2 + a.mat))}

def cost (C c : ℝ) (n : ℕ) (r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (C*((n:ℝ)+1)^3) * ex (-c*n*r^3)

def GoodTrial (B : ℝ) (t : Params) (C c r₀ R₀ : ℝ) : Prop :=
  0 < t.D ∧ 0 < t.β ∧ t.β ≤ 1 ∧ 0 < t.b ∧
  ∀ {n p : ℕ} {r : ℝ} {a : Spike n p} {H : Op n},
    0 < r → r ≤ r₀ → R₀ ≤ n*r^3 → (n:ℝ)*r^4 ≤ 1 →
    Inputs a H B 0 r → law n p (miss t r a H) ≤ cost C c n r

theorem measurable_accepts {Ω : Type} [MeasurableSpace Ω] {H : Ω → Op n}
    {x : Ω → E p} {M : Ω → Rect n p} (hH : Measurable H) (hx : Measurable x)
    (hM : Measurable M) (t : Params) (r : ℝ) :
    MeasurableSet {z | accepts t r (H z) (x z) (M z)} := by
  have hs : Measurable (fun z => start (x z)) := by
    have h := (normalize_measurable (n := p) 0).comp ((measurable_const (a := (0 : ℕ → E p))).prodMk hx)
    simpa only [Function.comp_def, Function.uncurry_apply_pair, start] using h
  simp only [accepts, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j ∈ range (steps t n r / width r)
  · simp only [hj,true_and]
    exact measurableSet_lt measurable_const (mstatistic ((mclip r t.D).comp hH) hs hM (block r j))
  simp [hj]
end GraphClustering.TrialSearch
end
