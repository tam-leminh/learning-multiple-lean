module
public import UniformOrder
public import NetGreedy
public import NetEval

/-! An auxiliary mesh with one-sided rounding. A single input is shared by all scales. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}


/-- Only provided quantities enter the list calculation. -/
structure Info where
  interaction : ℝ
  strength : ℝ
  moment : ℝ

def supplied (g : Given) (P : Population ℓ) : Info :=
  ⟨if g 0 then P.τ else 0, if g 1 then P.ν else 0, if g 2 then root P.η P.triple else 0⟩

abbrev Index (ℓ n : ℕ) :=
  (Fin ℓ → Fin (2*n+1)) × (Fin ℓ → Fin (2*n+1)) × Bool × Fin (n+1)

def grid (g : Given) (p : Info) (i : Index ℓ n) : Triple ℓ :=
  (fun j => (i.1 j : ℝ)/n, fun j => (i.2.1 j : ℝ)/n,
    if g 0 then p.interaction else
    if i.2.2.1 then (i.2.2.2 : ℝ)/n else -((i.2.2.2 : ℝ)/n))

def adjust (η : Param ℓ) (w : Triple ℓ) : Triple ℓ :=
  (fun i => w.1 i / massQ η w,fun i => w.2.1 i / √(massQ η w),w.2.2)

/-- The numerical test on the strength uses the finite arithmetic approximation. -/
structure Accept (n : ℕ) (η : Param ℓ) (τ₀ τ B : ℝ) (g : Given) (p : Info)
    (r : ℝ) (e : Triple ℓ) : Prop where
  valid : Valid η τ₀ τ B e
  interaction : g 0 = true → e.2.2 = p.interaction
  strength : g 1 = true → 0 < p.strength ∧
    |NetEval.approx n η e - 1/p.strength^2| ≤ r
  moment : g 2 = true → |root η e - p.moment| ≤ r

def entry (η : Param ℓ) (τ₀ τ B : ℝ) (g : Given) (p : Info)
    (r : ℝ) (i : Index ℓ n) : Option (Triple ℓ) :=
  let w := grid g p i
  if 1/2 ≤ massQ η w then
    let e := adjust η w
    if Accept n η τ₀ τ B g p r e then some e else none
  else none

def entries (n : ℕ) (η : Param ℓ) (τ₀ τ B : ℝ) (g : Given) (p : Info)
    (r : ℝ) : List (Triple ℓ) :=
  (Uniform.Ordered.items (Index ℓ n)).filterMap (entry η τ₀ τ B g p r)

def candidates (n : ℕ) (η : Param ℓ) (τ₀ τ B : ℝ) (g : Given) (p : Info)
    (M D s : ℝ) :=
  thin (D*s) (entries n η τ₀ τ B g p (M*s^2))

omit [NeZero ℓ] in
theorem grid_size (ℓ n : ℕ) :
    Fintype.card (Index ℓ n) = (2*n+1)^ℓ * (2*n+1)^ℓ * 2 * (n+1) := by
  simp [Index,mul_assoc]

omit [NeZero ℓ] in
theorem mem_entries {p : Info} :
    e ∈ entries n η τ₀ τ B g p r ↔
      (∃ i : Index ℓ n, 1/2 ≤ massQ η (grid g p i) ∧ adjust η (grid g p i) = e) ∧
      Accept n η τ₀ τ B g p r e := by
  simp only [entries,List.mem_filterMap,Uniform.Ordered.mem,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold entry at hi
    dsimp only at hi
    split_ifs at hi with h h'
    cases hi
    exact ⟨⟨i,h,rfl⟩,h'⟩
  · rintro ⟨⟨i,h,rfl⟩,h'⟩
    exact ⟨i,by simp only [entry,ite_eq_left h,ite_eq_left h']⟩

end GraphClustering.CandidateNet
end
