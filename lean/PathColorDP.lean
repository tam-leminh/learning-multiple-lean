module

public import PathColorUniform
public import CycleDAG

/-! Appendix N, Step 7. Exact arithmetic circuits for the subset table.
The previous layer is shared. First tabulate the sum over next vertices.
Then select the updated palette with one-hot vertex colors. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Cycle.Compute
open scoped Classical
namespace GraphClustering.Path.Color

variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}


/-- Indicator of a particular vertex color. -/
def hot {α : Type} [DecidableEq α] (c a : α) : ℝ := if c = a then 1 else 0

/-- The unnormalized output of the empty-palette state has the true
simple-path expansion, with the same coloring in both directions. -/
theorem table_simple_sum (W : Mat n) (c : Coloring n j) (v w : Fin n) :
    table W c j ∅ v w = ∑ p : Fin (j+1) → Fin n,
      if Function.Injective p ∧ p 0 = v ∧ p (Fin.last j) = w then
        if Function.Injective (c ∘ p) then product W p else 0
      else 0 := by
  have h := table_estimate W c v w
  rw [estimate, div_left_inj₀ (rho_pos _).ne', colorful] at h
  rw [h]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : Function.Injective (c ∘ p)
  · simp [hp, hp.of_comp]
  · simp [hp]

abbrev State (n j : ℕ) := Palette j × Fin n × Fin n

def state (W : Mat n) (c : Coloring n j) (k : ℕ) (a : State n j) : ℝ :=
  table W c k a.1 a.2.1 a.2.2

def advance (W : Mat n) (c : Coloring n j) (k : ℕ) (a : State n j) : ℝ :=
  ∑ u, W a.2.1 u * state W c k (a.1,u,a.2.2)

theorem state_zero (W : Mat n) (c : Coloring n j) (a : State n j) :
    state W c 0 a = ∑ b, hot (c a.2.1) b *
      (if b ∈ a.1 then 0 else if a.2.1 = a.2.2 then 1 else 0) := by
  rw [state, table]
  simp only [hot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

theorem state_step (W : Mat n) (c : Coloring n j) (k : ℕ) (a : State n j) :
    state W c (k+1) a = ∑ b, hot (c a.2.1) b *
      (if b ∈ a.1 then 0 else advance W c k (insert b a.1, a.2)) := by
  rw [state, table]
  simp only [hot, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rfl

theorem card_state (n j : ℕ) : Fintype.card (State n j) = 2^(j+1) * n^2 := by
  simp [State, Palette, pow_two]

/-- Each one-hot indicator may itself be computed at cost b. -/
def ColorInputs (S : Set (Ω → ℝ)) (b : ℕ) (c : Ω → Coloring n j) : Prop :=
  ∀ v a, Fits S b (fun x => hot (c x v) a)

variable {b : ℕ} {W : Ω → Mat n} {c : Ω → Coloring n j}

theorem ColorInputs.weaken (hc : ColorInputs S b c) {U : Set (Ω → ℝ)} (hs : S ⊆ U) :
    ColorInputs U b c := fun v a => (hc v a).weaken hs

theorem fits_state_zero (W : Ω → Mat n) (hc : ColorInputs S b c) (a : State n j) :
    Fits S ((j+1)*(b+2)) (fun x => state (W x) (c x) 0 a) := by
  simp only [state_zero]
  have hh := Fits.sum_univ (fun i : Fin (j+1) => fun x => hot (c x a.2.1) i *
      (if i ∈ a.1 then 0 else if a.2.1 = a.2.2 then 1 else 0))
      (fun i => (hc _ _).mul (Fits.const S _))
  rwa [Fintype.card_fin] at hh

theorem fits_advance {k : ℕ}
    (hW : ∀ i l, (fun x => W x i l) ∈ S)
    (hp : ∀ a, (fun x => state (W x) (c x) k a) ∈ S)
    (a : State n j) : Fits S (n*2) (fun x => advance (W x) (c x) k a) := by
  have hh := Fits.sum_univ (fun u x => W x a.2.1 u * state (W x) (c x) k (a.1,u,a.2.2))
    (fun u => (Fits.input (hW _ _)).mul (Fits.input (hp _)))
  rwa [Fintype.card_fin] at hh

theorem fits_state_step {k : ℕ}
    (hc : ColorInputs S b c) (hp : ∀ a, (fun x => advance (W x) (c x) k a) ∈ S)
    (a : State n j) : Fits S ((j+1)*(b+2)) (fun x => state (W x) (c x) (k+1) a) := by
  let term (i : Fin (j+1)) (x : Ω) :=
    if i ∈ a.1 then (0:ℝ) else advance (W x) (c x) k (insert i a.1,a.2)
  have ht (i : Fin (j+1)) : Fits S 0 (term i) := by
    by_cases hi : i ∈ a.1
    · simp only [term, hi, ↓reduceIte]
      exact Fits.const S 0
    · simp only [term, hi, ↓reduceIte]
      exact Fits.input (hp _)
  simp only [state_step]
  have hh := Fits.sum_univ (fun i x => hot (c x a.2.1) i * term i x)
    (fun i => (hc _ _).mul (ht i))
  rwa [Fintype.card_fin] at hh

def tableCost (n j b k : ℕ) :=
  2^(j+1) * n^2 * ((j+1)*(b+2) + k*(n*2+(j+1)*(b+2)))

theorem fitsAll_table (hW : ∀ i l, (fun x => W x i l) ∈ S)
    (hc : ColorInputs S b c) (k : ℕ) :
    FitsAll S (tableCost n j b k) 0 (fun a x => state (W x) (c x) k a) := by
  induction k with
  | zero =>
    have h := FitsAll.of_fits _ (fits_state_zero W hc)
    rw [card_state] at h
    simpa only [tableCost, zero_mul, add_zero] using h
  | succ k ih =>
    obtain ⟨T,hT,hp⟩ := ih
    have h₁ := FitsAll.of_fits _
      (fits_advance (fun i l => hT.inputs (hW i l)) hp)
    obtain ⟨U,hU,_,hu⟩ := hT.extendAll h₁ Set.Subset.rfl
    have h₂ := FitsAll.of_fits _ (fits_state_step (hc.weaken hU.inputs) hu)
    obtain ⟨V,hV,_,hv⟩ := hU.extendAll h₂ Set.Subset.rfl
    refine ⟨V, ?_, hv⟩
    rw [card_state] at hV
    convert hV using 1
    unfold tableCost
    ring

/-- Total arithmetic cost including a multiplication by the fixed
normalizing constant for each pair of endpoints. -/
def estimateCost (n j b : ℕ) := tableCost n j b j + n^2

theorem fitsAll_estimate (hW : ∀ i l, (fun x => W x i l) ∈ S)
    (hc : ColorInputs S b c) :
    FitsAll S (estimateCost n j b) 0
      (fun e : Fin n × Fin n => fun x => estimate (W x) (c x) e.1 e.2) := by
  obtain ⟨U,hU,hu⟩ := fitsAll_table hW hc j
  have hh (e : Fin n × Fin n) : Fits U 1 (fun x => estimate (W x) (c x) e.1 e.2) := by
    refine ((Fits.input (hu (∅,e))).mul (Fits.const _ (rho j)⁻¹)).congr fun x => ?_
    simpa only [state, div_eq_mul_inv] using table_estimate (W x) (c x) e.1 e.2
  obtain ⟨V,hV,_,hv⟩ := hU.extendAll (FitsAll.of_fits _ hh) Set.Subset.rfl
  refine ⟨V, ?_, hv⟩
  simpa only [Fintype.card_prod, Fintype.card_fin, mul_one, ← pow_two, estimateCost] using hV

end GraphClustering.Path.Color
end
