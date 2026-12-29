module
public import PathSamplerFit
public import PathPatternCostModel
public import PathPatternCodeModel

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree Finset
open scoped Classical

abbrev Seg (n L : ℕ) := Σ j : Fin (L+1), (Fin (j.val+1) ↪ Fin n)
abbrev Mask (K : ℕ) := Finset (Fin K × Bool)

variable {K n L ℓ : ℕ}

def start (s : Seg n L) := s.2 0
def stop (s : Seg n L) := s.2 (Fin.last s.1.val)
def side (s : Seg n L) (b : Bool) := if b then stop s else start s
def hit (s : Seg n L) (i : Fin n) : Prop := ∃ k, s.2 k = i
def edge (v w : Fin n) : Edge n := (min v w, max v w)
def step (s : Seg n L) (j : Fin s.1.val) := edge (s.2 j.castSucc) (s.2 j.succ)
def ends (p : Fin K → Seg n L) := univ.image (fun z : Fin K × Bool => side (p z.1) z.2)
def verts (p : Fin K → Seg n L) (o : Option (Fin n)) : Finset (Fin n) :=
  o.toFinset ∪ univ.biUnion (fun a => univ.image (p a).2)
def traversed (p : Fin K → Seg n L) : Finset (Edge n) :=
  univ.biUnion (fun a => univ.image (step (p a)))
def extra (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) : Finset (Edge n) :=
  o.toFinset.biUnion fun i => a.image (fun z => edge i (side (p z.1) z.2))
def edges (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :=
  traversed p ∪ extra p o a
def excess (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :=
  (edges p o a).card + 1 - (verts p o).card
def total (p : Fin K → Seg n L) := ∑ k, (p k).1.val
def Connected (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) : Prop :=
  ∀ P : Fin n → Prop, (∀ e ∈ edges p o a, P e.1 ↔ P e.2) →
    ∀ v ∈ verts p o, ∀ w ∈ verts p o, P v ↔ P w
def Good (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) : Prop :=
  Connected p o a ∧ ∀ e ∈ extra p o a, e.1 < e.2

def weight (η : Param ℓ) (x : Fin n → Label ℓ) (g : Graph n) (t : ℝ) (s : Seg n L) : ℝ :=
  t ^ s.1.val * product (centered (fromGraph η g (fun v => (x v).1))) s.2
def indicator (g : Graph n) (p : Fin K → Seg n L) (o : Option (Fin n)) (a : Mask K) :=
  ∏ e ∈ extra p o a, Path.bit (g e)
def Local (p : Fin K → Seg n L) (F : (Fin n → Label ℓ) → Graph n → ℝ) : Prop :=
  ∀ x g g', Upper g → Upper g' →
    (∀ e : Edge n, e.1 ∈ ends p ∨ e.2 ∈ ends p → g e = g' e) → F x g = F x g'

def coeff (d : Fin n → ℕ) (e : Candidate) (s : Seg n L) : ℝ :=
  if s.1.val = 0 then e.g (d (start s)) else e.h (d (start s)) * e.h (d (stop s))

abbrev avg (η : Param ℓ) (τ : ℝ) (F : (Fin n → Label ℓ) → Graph n → ℝ) :=
  ∑ x, (∏ v, labelWeight η (x v)) * edgeAvg (edgeRate η τ x) (F x)

end GraphClustering.Path.Walk
end
