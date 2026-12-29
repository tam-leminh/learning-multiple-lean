module

public import ProbeFallback
public import ProbeFresh

/-! The two observable updates and the full history of projected products.
The additive matrix X denotes the deterministic shift in the noise representation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


abbrev E (n : ℕ) := V (Fin n)
abbrev Op (n : ℕ) := End (Fin n)
abbrev Rect (n p : ℕ) := Mat (Fin n) (Fin p)
abbrev Hist (n p : ℕ) := (ℕ → E n) × (ℕ → E p) × (ℕ → E n) × (ℕ → E p)

def W (s : Hist n p) := s.1
def Q (s : Hist n p) := s.2.1
def A (s : Hist n p) := s.2.2.1
def B (s : Hist n p) := s.2.2.2
def leftP (i : ℕ) (s : Hist n p) := cut i (W s)
def rightP (i : ℕ) (s : Hist n p) := cut (i+1) (Q s)
def initial (e : E p) : Hist n p := (0,Function.update 0 0 e,0,0)

def Ready (i : ℕ) (s : Hist n p) := Frame i (W s) ∧ Frame (i+1) (Q s)
def Middle (i : ℕ) (s : Hist n p) := Frame (i+1) (W s) ∧ Frame (i+1) (Q s)

def act (i : ℕ) (s : Hist n p) (x : E n) :=
  leftP i s ((√n)⁻¹ • x)
def vec (i : ℕ) (s : Hist n p) (K : Op n) (a : E n) :=
  leftP i s (K a)
def turn (i : ℕ) (s : Hist n p) (a : E n) (K : Op n) :=
  normalize i (W s) (vec i s K a)
def respond (i : ℕ) (s : Hist n p) (y : E p) :=
  rightP i s ((√p)⁻¹ • y)
def advance (i : ℕ) (s : Hist n p) (b : E p) :=
  normalize (i+1) (Q s) b

def column (K : Op n) (X : Rect n p) (i : ℕ) (s : Hist n p) (g : E n) : Hist n p :=
  let a := act i s (g + X (Q s i))
  (Function.update (W s) i (turn i s a K), Q s, Function.update (A s) i a, B s)

def row (X : Rect n p) (i : ℕ) (s : Hist n p) (f : E p) : Hist n p :=
  let b := respond i s (f + adjoint X (W s i))
  (W s, Function.update (Q s) (i+1) (advance i s b), A s, Function.update (B s) i b)

theorem ready_zero {e : E p} (he : ‖e‖ = 1) : Ready 0 (initial (n := n) e) :=
  ⟨empty_frame _,(empty_frame _).extend (by intro k hk; omega) he⟩

theorem ready_column {s : Hist n p} (hs : Ready i s) (hi : i < n)
    (K : Op n) (X : Rect n p) (g : E n) : Middle i (column K X i s g) := by
  have h := normalize_spec hs.1 hi (hs.1.image (K (act i s (g + X (Q s i)))))
  exact ⟨hs.1.extend h.1 h.2,hs.2⟩

theorem middle_row {s : Hist n p} (hs : Middle i s) (hi : i+1 < p)
    (X : Rect n p) (f : E p) : Ready (i+1) (row X i s f) := by
  have h := normalize_spec hs.2 hi (hs.2.image ((√p)⁻¹ • (f + adjoint X (W s i))))
  exact ⟨hs.1,hs.2.extend h.1 h.2⟩

end GraphClustering.Probe
end
