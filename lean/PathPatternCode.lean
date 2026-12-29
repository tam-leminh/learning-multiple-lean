module

public import PathPatternSum
public import PathPatternCostGraph

/-! Lemma 18, Step 3. Finite codes for suppressed walk patterns. Each
path carries a start label and an ordered list of directed chain uses.
The remaining fixed-size table records marks and extra edge incidences.
Padding and inconsistent codes can only increase the counting bound. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset

namespace GraphClustering.Path.Pattern

variable {K m N t g : ℕ}

/-- Distinguish exceptional vertices from the interior positions of chains. -/
abbrev VertexName := ℕ ⊕ (ℕ × ℕ)

/-- End label, chain number, length in edges, and direction.
The initial label is shared with the previous endpoint. -/
abbrev ChainUse (N : ℕ) := Fin N × Fin N × Fin N × Bool

/-- The marked vertex, and two endpoint labels of a possible added edge.
Unused entries may be filled with a designated dummy label. -/
abbrev Marks (m N : ℕ) := Fin m → Fin N × Fin N × Fin N

abbrev Suppressed (K m N : ℕ) :=
  (Fin K → Fin N × List (ChainUse N)) × Marks m N

abbrev Expanded (K m : ℕ) :=
  (Fin K → List VertexName) × (Fin m → ℕ × ℕ × ℕ)

/-- Recover all vertices after the start of one chain. Reversing a use
reverses the interior positions without creating new vertex labels. -/
def chainVertices (s : ChainUse N) : List VertexName :=
  let l := s.2.2.1.val
  if l = 0 then [] else
    ((List.range (l-1)).map fun i =>
      Sum.inr (s.2.1.val, if s.2.2.2 then l-2-i else i)) ++ [Sum.inl s.1.val]

theorem chainVertices_length (s : ChainUse N) :
    (chainVertices s).length = s.2.2.1.val := by
  unfold chainVertices
  dsimp only
  split <;> simp <;> omega

def expand (d : Suppressed K m N) : Expanded K m :=
  (fun k => Sum.inl (d.1 k).1.val :: (d.1 k).2.flatMap chainVertices,
    fun i => ((d.2 i).1.val, (d.2 i).2.1.val, (d.2 i).2.2.val))

/-- At most one record per breakpoint. There are at most t chains of
positive length, and at most t + K path vertices in addition to the marks. -/
def slots (m g : ℕ) := 2*g + 3*m

def alphabet (K m t : ℕ) := (K + m + 2) * (1+t)

def codeRank (K m : ℕ) := (1 + 4*(2+3*m))*K + 3*m

theorem alphabet_space (K m t : ℕ) : t + K + m + 2 ≤ alphabet K m t := by
  unfold alphabet
  rw [Nat.mul_add, Nat.mul_one]
  have := Nat.le_mul_of_pos_left t (by omega : 0 < K+m+2)
  omega

abbrev Code (K m N g : ℕ) :=
  (Fin K → Fin N × (Fin (slots m g) → ChainUse N)) × Marks m N

def decode (c : Code K m N g) : Expanded K m :=
  expand (K := K) (m := m) (N := N)
    (fun k => ((c.1 k).1, List.ofFn (c.1 k).2), c.2)

private def blank (h : 0 < N) : ChainUse N := (⟨0,h⟩, ⟨0,h⟩, ⟨0,h⟩, false)

private theorem unpack {b : ℕ} (hN : 0 < N) (l : List (ChainUse N))
    (hl : l.length ≤ b) :
    (List.ofFn (fun i : Fin b => l.getD i.val (blank hN))).flatMap chainVertices =
      l.flatMap chainVertices := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [List.ofFn_add, List.flatMap_append]
  have h₁ : (fun i : Fin l.length => l.getD i.val (blank hN)) = l.get := by
    funext i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  have h₂ : (fun i : Fin a => l.getD (l.length + i.val) (blank hN)) =
      (fun _ => blank hN) := by
    funext i
    simp [List.getD_eq_getElem?_getD]
  simp only [Fin.val_castLE, Fin.val_natAdd, h₁, h₂, List.ofFn_get]
  have hz : (List.ofFn (fun _ : Fin a => blank hN)).flatMap chainVertices = [] := by
    simp [List.flatMap_eq_nil_iff, chainVertices, blank]
  rw [hz, List.append_nil]

/-- The variable-length lists embed into the fixed slots. No canonical
ordering of chains or choice of representatives is required for this step. -/
theorem exists_code (hN : 0 < N) (d : Suppressed K m N)
    (h : ∀ k, (d.1 k).2.length ≤ slots m g) :
    ∃ c : Code K m N g, decode c = expand d := by
  refine ⟨(fun k => ((d.1 k).1, fun i => (d.1 k).2.getD i.val (blank hN)), d.2), ?_⟩
  refine Prod.ext ?_ rfl
  funext k
  exact congrArg (List.cons (Sum.inl (d.1 k).1.val)) (unpack hN _ (h k))

theorem code_card (hN : 2 ≤ N) :
    Fintype.card (Code K m N g) ≤ N ^ (codeRank K m * (g+1)) := by
  simp only [Code, ChainUse, Marks, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  have hs : N * (N * (N * 2)) ≤ N^4 := by
    calc
      _ ≤ N * (N * (N * N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ hN))
      _ = _ := by ring
  refine le_trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left N (Nat.pow_le_pow_left hs _)) K)) ?_
  rw [show N * (N * N) = N^3 by ring, ← pow_mul, ← pow_mul, ← pow_succ',
    ← pow_mul, ← pow_add]
  apply Nat.pow_le_pow_right (by omega)
  unfold slots codeRank
  nlinarith [Nat.zero_le (m*K*g), Nat.zero_le (K*g), Nat.zero_le (m*g)]

variable {ι : Type*} {s : Finset ι} {L : ℕ} {C : ℝ} {T E G : ι → ℕ}

/-- Relabeling the recovered vertex names, taking an isomorphism class,
or forgetting unused fields may all be folded into read. -/
def HasSuppression (K m : ℕ) (read : Expanded K m → ι) (i : ι) (t g : ℕ) : Prop :=
  ∃ d : Suppressed K m (alphabet K m t),
    (∀ k, (d.1 k).2.length ≤ slots m g) ∧ read (expand d) = i

theorem count_of_suppression (read : Expanded K m → ι)
    (hC : (K : ℝ) + m + 2 ≤ C)
    (h : ∀ i ∈ s, HasSuppression K m read i (T i) (G i)) (t g : ℕ) :
    ((s.filter fun i => T i = t ∧ G i = g).card : ℝ) ≤
      (C * (1+t)) ^ (codeRank K m * (g+1)) := by
  classical
  let N := alphabet K m t
  have hN : 2 ≤ N := by
    unfold N
    exact le_trans (by omega) (alphabet_space K m t)
  let D : Code K m N g → ι := fun c => read (decode c)
  have hsub : (s.filter fun i => T i = t ∧ G i = g) ⊆ univ.image D := by
    intro i hi
    obtain ⟨hi, ht, hg⟩ := mem_filter.mp hi
    have hd := h i hi
    rw [ht, hg] at hd
    obtain ⟨d, hl, he⟩ := hd
    obtain ⟨c,hc⟩ := exists_code (by omega : 0 < N) d hl
    exact mem_image.mpr ⟨c, mem_univ _, (congrArg read hc).trans he⟩
  have hcard := (card_le_card hsub).trans
    (card_image_le.trans (card_univ.le.trans (code_card hN)))
  refine le_trans (b := (N:ℝ) ^ (codeRank K m * (g+1))) (by exact_mod_cast hcard) ?_
  apply pow_le_pow_left₀ (by positivity)
  unfold N alphabet
  push_cast
  exact mul_le_mul_of_nonneg_right hC (by positivity)

/-- Coverage by bounded compressed lists suffices. The lists need not be
unique and there is no assumption of an injection between patterns and codes. -/
theorem counts_of_suppression (read : Expanded K m → ι)
    (hC : (K : ℝ) + m + 2 ≤ C)
    (h : ∀ i ∈ s, HasSuppression K m read i (T i) (G i))
    (hcut : ∀ i ∈ s, T i ≤ K * L) (hcov : ∀ i ∈ s, T i ≤ K * E i) :
    PatternCounts C (codeRank K m) K L s T E G :=
  ⟨hcut, hcov, count_of_suppression read hC h⟩

end GraphClustering.Path.Pattern
end
