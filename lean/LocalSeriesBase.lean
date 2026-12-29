module

public import LocalAtom

/-! Separate a path's two exterior endpoint degrees from its interior
degrees. The interior marks have product mass one even when the function
of the endpoints is signed. -/

@[expose] public section
noncomputable section

namespace GraphClustering.LocalLaw.AtomSeries

open GraphClustering.Degree

def interiorSize : Coord → ℕ
  | .inl _ => 0
  | .inr (j, _, _) => j

/-- The two endpoint degrees each include one edge of a positive-length path. -/
def degreeIndex : Coord → Coord
  | .inl k => .inl k
  | .inr (j, k, l) => .inr (j, k + 1, l + 1)

theorem degreeIndex_injective : Function.Injective degreeIndex := by
  rintro (k | ⟨j, k, l⟩) (k' | ⟨j', k', l'⟩) <;> simp [degreeIndex]

def placeEndpoints {j : ℕ} (k l : ℕ) (d : Fin j → ℕ) : Fin (j+2) → ℕ :=
  Fin.cons k (Fin.snoc d l)

@[simp] theorem placeEndpoints_zero {j : ℕ} (k l : ℕ) (d : Fin j → ℕ) :
    placeEndpoints k l d 0 = k := by simp [placeEndpoints]

@[simp] theorem placeEndpoints_last {j : ℕ} (k l : ℕ) (d : Fin j → ℕ) :
    placeEndpoints k l d (Fin.last (j+1)) = l := by
  rw [placeEndpoints, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]

@[simp] theorem placeEndpoints_inner {j : ℕ} (k l : ℕ) (d : Fin j → ℕ) (i : Fin j) :
    placeEndpoints k l d i.succ.castSucc = d i := by
  rw [placeEndpoints, Fin.castSucc_succ, Fin.cons_succ, Fin.snoc_castSucc]

abbrev Marked := Σ i : Coord, Fin (interiorSize i) → ℕ

def assemble : Marked → Atom
  | ⟨.inl k, _⟩ => ⟨0, fun _ => k⟩
  | ⟨.inr (j, k, l), d⟩ => ⟨j + 1, placeEndpoints (j := j) k l d⟩

private def decompose : Atom → Marked
  | ⟨0, d⟩ => ⟨.inl (d 0), fun _ => 0⟩
  | ⟨j+1, d⟩ => ⟨.inr (j, d 0, d (Fin.last (j+1))), fun i => d i.succ.castSucc⟩

private def atomEquiv : Marked ≃ Atom where
  toFun := assemble
  invFun := decompose
  left_inv := by
    rintro ⟨(k | ⟨j, k, l⟩), d⟩
    · simp only [assemble, decompose]
      exact congrArg (Sigma.mk (β := fun i => Fin (interiorSize i) → ℕ) (.inl k))
        (Subsingleton.elim (α := Fin 0 → ℕ) _ _)
    · change Fin j → ℕ at d
      let mk := fun (u v : ℕ) (w : Fin j → ℕ) => (⟨.inr (j, u, v), w⟩ : Marked)
      change mk (placeEndpoints k l d 0) (placeEndpoints k l d (Fin.last (j+1)))
        (fun i => placeEndpoints k l d i.succ.castSucc) = mk k l d
      simp only [placeEndpoints_zero, placeEndpoints_last, placeEndpoints_inner]
  right_inv := by
    rintro ⟨(_ | j), d⟩
    · have h : (fun _ : Fin 1 => d 0) = d := by
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
      exact congrArg (Sigma.mk (β := fun j => Fin (j+1) → ℕ) 0) h
    · have h : placeEndpoints (d 0) (d (Fin.last (j+1))) (fun i : Fin j =>
          d i.succ.castSucc) = d := by
        funext i
        refine Fin.cases (placeEndpoints_zero _ _ _) (fun u => ?_) i
        refine Fin.lastCases ?_ (fun v => ?_) u
        · rw [Fin.succ_last, placeEndpoints_last]
        · rw [Fin.succ_castSucc, placeEndpoints_inner]
      exact congrArg (Sigma.mk (β := fun j => Fin (j+1) → ℕ) (j+1)) h

private theorem prod_hasSum {p : ℕ → ℝ} (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k) (j : ℕ) :
    HasSum (fun d : Fin j → ℕ => ∏ i, p (d i)) 1 := by
  induction j with
  | zero =>
    simp
  | succ j ih =>
    have hs := hp.mul ih (hp.summable.mul_of_nonneg ih.summable hn
      (fun _ => Finset.prod_nonneg fun _ _ => hn _))
    rw [one_mul] at hs
    apply (Fin.consEquiv (fun _ : Fin (j+1) => ℕ)).hasSum_iff.mp
    refine hs.congr_fun fun x => ?_
    simp only [Function.comp_apply, Fin.prod_univ_succ, Fin.consEquiv,
      Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]

private theorem spread_hasSum {p : ℕ → ℝ} (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k)
    {g : Coord → ℝ} {r : ℝ} (hg : HasSum g r) :
    HasSum (fun a : Marked => g a.1 * ∏ i, p (a.2 i)) r := by
  let f := fun a : Marked => g a.1 * ∏ i, p (a.2 i)
  have hw (i : Coord) : HasSum (fun d => |f ⟨i,d⟩|) |g i| := by
    have ht := (prod_hasSum hp hn (interiorSize i)).mul_left |g i|
    rw [mul_one] at ht
    refine ht.congr_fun fun d => ?_
    exact (abs_mul _ _).trans (congrArg (|g i| * ·)
      (abs_of_nonneg (Finset.prod_nonneg fun _ _ => hn _)))
  have hf : Summable f := by
    apply Summable.of_abs
    apply (summable_sigma_of_nonneg (fun _ => abs_nonneg _)).2
    refine ⟨fun i => (hw i).summable, ?_⟩
    exact hg.summable.abs.congr fun i => (hw i).tsum_eq.symm
  have hj (i : Coord) : HasSum (fun d => f ⟨i,d⟩) (g i) := by
    simpa only [mul_one] using (prod_hasSum hp hn (interiorSize i)).mul_left (g i)
  exact (hf.hasSum.sigma hj).unique hg ▸ hf.hasSum

theorem hasSum_atoms {p : ℕ → ℝ} (hp : HasSum p 1) (hn : ∀ k, 0 ≤ p k)
    {g : Coord → ℝ} {r : ℝ} (hg : HasSum g r)
    (hzero : ∀ i ∉ Set.range degreeIndex, g i = 0)
    {f : Atom → ℝ}
    (hf : ∀ a : Marked, f (assemble a) = g (degreeIndex a.1) * ∏ i, p (a.2 i)) :
    HasSum f r :=
  atomEquiv.hasSum_iff.mp
    ((spread_hasSum hp hn ((degreeIndex_injective.hasSum_iff hzero).2 hg)).congr_fun hf)

end GraphClustering.LocalLaw.AtomSeries
end
