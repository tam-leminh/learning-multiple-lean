module

public import NetProgram

/-! The order of each list is fixed by the sorted mesh and the greedy scan. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSweep

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle

variable {ℓ n m : ℕ} [NeZero ℓ] {F : Classes ℓ} {B : ℝ} {g : Given} {S : Setup F B}
  {I : Type}


/-- Enumerate the supplied lists in order, with the first list assigned level j. -/
def tag (j : ℕ) : List (List I) → List (ℕ × I)
  | [] => []
  | xs :: xss => xs.map (Prod.mk j) ++ tag (j+1) xss

theorem mem_tag (j : ℕ) (xss : List (List I)) (a : ℕ) (i : I) :
    (a,i) ∈ tag j xss ↔ ∃ t < xss.length, a = j + t ∧ ∃ xs, xss[t]? = some xs ∧ i ∈ xs := by
  induction xss generalizing j with
  | nil => simp [tag]
  | cons xs xss ih =>
    rw [tag, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨x,hx,h⟩ | ⟨t,ht,ha,h⟩)
      · cases h
        exact ⟨0,by simp,rfl,xs,rfl,hx⟩
      · exact ⟨t+1,by simpa,by omega,h⟩
    · rintro ⟨_|t,ht,ha,ys,hy,hi⟩
      · simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
        subst ys
        exact Or.inl ⟨i,hi,by simp [ha]⟩
      · exact Or.inr ⟨t,by simpa using ht,by omega,ys,hy,hi⟩

/-- Both preprocessing and the enumeration program are fixed before either
the graph or the supplied side information is read. -/
def rows (S : Setup F B) (g : Given) (a : CandidateNet.Info) (x : Graph n) :
    List (List (Work.Packet ℓ)) :=
  Work.canonicalSweep n (F.weak/2) F.strong B g (searchHorizon n) ⟨CandidateNet.fit F x,a,S.radius,S.separation,1⟩

theorem rows_program (h : S.computable n) (g : Given) :
    ∃ a : Pre ℓ n, ∃ c : Work.Machine ℓ, ∀ (x : Graph n) (p : CandidateNet.Info),
      let d := degreeInput x
      let y := S.input a d p
      let k := searchHorizon n
      a.Safe F d ∧ a.output F d = CandidateNet.fit F x ∧ c.sweepSafe k y ∧
        a.ops + c.sweepWork k y ≤ totalCost F * (n+1)^bound ℓ ∧ rows S g p x = c.sweep k y := by
  refine ⟨h.choose,(h.choose_spec g).choose,?_⟩
  intro x p d y k
  obtain ⟨ha,he,hc,hw,ho,_⟩ := (h.choose_spec g).choose_spec x p
  exact ⟨ha,he,hc,hw,ho.symm⟩

theorem rows_length (h : S.computable n) (g : Given) (p : CandidateNet.Info) (x : Graph n) :
    (rows S g p x).length = searchHorizon n := by
  obtain ⟨_,_,hh⟩ := rows_program h g
  rw [(hh x p).2.2.2.2,Work.Machine.sweep_length]

theorem rows_spec (h : S.computable n) (g : Given) (p : CandidateNet.Info)
    (x : Graph n) (j : ℕ) (hj : j < searchHorizon n) :
    ∃ xs, (rows S g p x)[j]? = some xs ∧ (xs.map Prod.fst).Nodup ∧
      ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ xs ↔
        e ∈ S.net n (CandidateNet.fit F x) g p (j+1) ∧ v = Degree.covariance (CandidateNet.fit F x) e := by
  rw [rows,← ((h.choose_spec g).choose_spec x p).2.2.2.2.1]
  exact ((h.choose_spec g).choose_spec x p).2.2.2.2.2 j hj

theorem mem_rows (h : S.computable n) (g : Given) (p : CandidateNet.Info) (x : Graph n)
    (j : ℕ) (e : Triple ℓ) (v : ℝ) :
    (j,e,v) ∈ tag 1 (rows S g p x) ↔
      j ∈ Icc 1 (searchHorizon n) ∧ e ∈ S.net n (CandidateNet.fit F x) g p j ∧
        v = Degree.covariance (CandidateNet.fit F x) e := by
  rw [mem_tag, rows_length h, mem_Icc]
  constructor
  · rintro ⟨t,ht,he,xs,hx,hi⟩
    obtain ⟨ys,hy,_,hh⟩ := rows_spec h g p x t ht
    have hxy : xs = ys := Option.some.inj (hx.symm.trans hy)
    subst ys
    rw [show j = t + 1 by omega]
    exact ⟨by omega,(hh _ _).mp hi⟩
  · rintro ⟨hj,hh⟩
    obtain ⟨xs,hx,_,hi⟩ := rows_spec h g p x (j-1) (by omega)
    exact ⟨j-1,by omega,by omega,xs,hx,(hi _ _).mpr (by rwa [show j-1+1 = j by omega])⟩

omit [NeZero ℓ] in
theorem run_length (c : Work.Machine ℓ) (y : Work.Args ℓ) : (c.run y).length ≤ c.work y := by
  have h := Nat.mul_le_mul_left (c.run y).length (show 1 ≤ 2 * ℓ + 8 by omega)
  rw [Nat.mul_one] at h
  unfold Work.Machine.work
  omega

omit [NeZero ℓ] in
theorem sweep_size (c : Work.Machine ℓ) (k j : ℕ) (y : Work.Args ℓ) :
    (tag j (c.sweep k y)).length + (c.sweep k y).length ≤ c.sweepWork k y := by
  induction k generalizing j y with
  | zero => simp [tag, Work.Machine.sweep, Work.Machine.sweepWork]
  | succ k ih =>
    rw [Work.Machine.sweep, tag, List.length_append, List.length_map, List.length_cons,
      Work.Machine.sweepWork]
    have := run_length c y.halve
    have := ih (j+1) y.halve
    omega

theorem rows_size (S : Setup F B) (h : S.computable n) (g : Given) (p : CandidateNet.Info) (x : Graph n) :
    (tag 1 (rows S g p x)).length + (rows S g p x).length ≤ totalCost F * (n+1)^bound ℓ := by
  obtain ⟨a,c,hc⟩ := rows_program h g
  obtain ⟨_,_,_,hw,he⟩ := hc x p
  rw [he]
  exact (sweep_size c _ _ _).trans ((Nat.le_add_left _ _).trans hw)

end GraphClustering.GraphSweep
end
