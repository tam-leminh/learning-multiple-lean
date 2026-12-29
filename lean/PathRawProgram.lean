module

public import PathRawLookup
public import Lemma18Algorithm
public import GraphSweepCost

/-! Polynomial evaluation of the randomized path matrix from the graph and two independent strings of bits. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Replicate GraphClustering.GraphSample GraphClustering.Cycle.Compute
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Path.Raw

variable {n ℓ j : ℕ} [NeZero ℓ]

open GraphSweepCost

omit [NeZero ℓ] in
private theorem table_poly {f : ℕ → ℕ} (h : Poly (fun n _ => f n)) :
    Poly (fun n _ => tableCost (f n)) :=
  h.mul ((h.mul (const 3)).add (const 2))

omit [NeZero ℓ] in
theorem center_poly (ℓ j : ℕ) : Poly (fun n _ => centerCost ℓ n j) := by
  have hd := table_poly (f := fun n => n^2+1) ((rows.pow 2).add (const 1))
  have hf : Poly (fun n _ => freqCost n) := (rows.mul (hd.add (const 1))).add (const 1)
  have hh := (rows.add (const 1)).pow (2*ℓ)
  have hr : Poly (fun n _ => fitCost ℓ n) :=
    ((rows.mul (rows.pow 2)).add ((const (2*ℓ)).mul hf)).add
      ((const (2*ℓ)).mul (table_poly (f := fun n => (n+1)^(2*ℓ)) hh))
  have hk : Poly (fun n _ => keys ℓ n j) :=
    hh.mul (((rows.pow 2).add (const 1)).mul
      ((const 2).mul (((rows.pow j).pow 3).add (const 1))))
  exact (hr.add (rows.mul (table_poly (f := fun n => keys ℓ n j) hk))).add
    ((rows.pow 2).mul (const (2*ℓ+5)))

def circuitCost (ℓ n j k L : ℕ) :=
  centerCost ℓ n j + Color.approxCost n L (n^k) (Color.trialCost L n)

def flips (n j k L : ℕ) :=
  n * Color.width ((n^j)^3) + Color.bitCount n L (n^k) n

/-- The only varying inputs are the graph, t, the posterior bits and
the coloring bits. The fit can be any fixed function of the histogram. -/
structure Program (ℓ n j k L c d : ℕ) [NeZero ℓ] : Prop where
  cost : flips n j k L + circuitCost ℓ n j k L ≤ c * (n+1)^d
  circuit : ∀ (f : Histogram ℓ → Param ℓ)
    {Ω : Type} {S : Set (Ω → ℝ)} {g : Ω → Graph n} {t : Ω → ℝ}
    {w : Ω → Words n j} {z : Ω → Color.Bits n L (n^k) n},
    (∀ e, (fun x => Path.bit (g x e)) ∈ S) →
    (∀ v, BitPosterior.WordInputs S (fun x => w x v)) →
    Color.BitInputs S z → t ∈ S →
    FitsAll S (circuitCost ℓ n j k L) 0 (fun a : Fin n × Fin n => fun x =>
      Color.approximate (data f (g x) (w x)) (Color.bitDraws (z x)) (t x) a.1 a.2)

/-- The polynomial bound holds for all graphs, including inputs outside
the statistical support, and every possible value of the random bits. -/
theorem full_cost (ℓ j p : ℕ) [NeZero ℓ] :
    ∃ c d : ℕ, ∀ {n L k : ℕ}, 0 < n → Color.BitProgram n L k p → Program ℓ n j k L c d := by
  have ha := ((rows.mul ((rows.pow j).pow 3)).add (center_poly ℓ j)).add
    ((const 29).mul (rows.pow p))
  obtain ⟨c,d,hpoly⟩ := ha
  refine ⟨c,d,?_⟩
  intro n L k hn h
  constructor
  · have hp := hpoly n 0
    rw [add_zero] at hp
    refine le_trans ?_ hp
    have hw := Nat.mul_le_mul_left n (Color.width_le ((n^j)^3))
    unfold flips circuitCost
    rw [add_add_add_comm]
    exact add_le_add (add_le_add_left hw _) h.cost
  · intro f Ω S g t w z hg hw hz ht
    obtain ⟨T,hr,hc⟩ := center_registers f hn hg hw
    have hb : Color.BitInputs T z := fun l i v a b => hr.inputs (hz l i v a b)
    have he := h.circuit (d := fun x => data f (g x) (w x)) hc hb (hr.inputs ht)
    obtain ⟨U,hu,_,hout⟩ := hr.extendAll he (Set.Subset.refl _)
    exact ⟨U,hu,hout⟩

end GraphClustering.Path.Raw
end
