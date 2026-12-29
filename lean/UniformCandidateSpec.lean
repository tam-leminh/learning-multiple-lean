module

public import UniformCandidateSize

/-! Link the ordered lists to the finite sets at every level, without
an assumption that a separate preprocessing program is available. -/

@[expose] public section
namespace GraphClustering.UniformCandidate

open Finset Degree CandidateNet Inference Cube GraphSweep LocalLaw Replicate GraphClustering.Cycle
open CandidateNet.Work (Args Packet canonical canonicalSweep)
open scoped Classical

variable {ℓ n : ℕ} {B : ℝ} {F : Classes ℓ} {x : Args ℓ}

theorem canonical_spec (n : ℕ) (w s B : ℝ) (g : Given) (hr : 0 ≤ x.D*x.s) :
    let ys := canonical n w s B g x
    (ys.map Prod.fst).Nodup ∧
      ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ ys ↔
        e ∈ candidates n x.fit w s B g x.info x.M x.D x.s ∧ v = Degree.covariance x.fit e := by
  let ys := (Work.keptAt (Work.mesh ℓ n) w s B g x).map (Work.pack x)
  let zs := Work.select (separation ℓ) (x.D*x.s) ys
  have he : (zs.map Prod.fst).toFinset = candidates n x.fit w s B g x.info x.M x.D x.s := by
    unfold zs ys
    rw [Work.select_eq (separates ℓ) hr,List.map_map]
    exact congrArg (thin _) (List.map_id _)
  have hv : ∀ a ∈ zs, a.2 = Degree.covariance x.fit a.1 := by
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp (Work.select_mem _ _ ys _ ha)
    rfl
  dsimp only
  rw [canonical,← Work.select_ordered (separates ℓ) hr]
  refine ⟨Work.select_nodup (separates ℓ) hr _,?_⟩
  intro e v
  rw [← he,List.mem_toFinset,List.mem_map]
  constructor
  · intro h
    exact ⟨⟨(e,v),h,rfl⟩,hv _ h⟩
  · rintro ⟨⟨⟨e',v'⟩,hm,rfl⟩,rfl⟩
    exact (Prod.ext rfl (hv _ hm) : (e',v') = (e',Degree.covariance x.fit e')) ▸ hm

theorem canonical_length (n : ℕ) (w s B : ℝ) (g : Given) (k : ℕ) (x : Args ℓ) :
    (canonicalSweep n w s B g k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [canonicalSweep,List.length_cons,ih]

theorem canonical_at (n : ℕ) (w s B : ℝ) (g : Given) {k j : ℕ} (x : Args ℓ)
    (h : j < k) :
    (canonicalSweep n w s B g k x)[j]? = some (canonical n w s B g (x.atLevel (j+1))) := by
  induction k generalizing j x with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [canonicalSweep,Work.Args.halve,Work.Args.atLevel]
    | succ j =>
      have he : x.halve.atLevel (j+1) = x.atLevel (j+1+1) := by
        simp only [Work.Args.halve,Work.Args.atLevel,div_div,pow_succ' _ (j+1)]
      rw [canonicalSweep,List.getElem?_cons_succ,ih _ (Nat.lt_of_succ_lt_succ h),he]

variable [NeZero ℓ]

theorem rows_length (S : Setup F B) (g : Given) (p : CandidateNet.Info) (x : Graph n) :
    (rows S g p x).length = searchHorizon n := canonical_length ..

theorem rows_spec (S : Setup F B) (g : Given) (p : CandidateNet.Info) (x : Graph n)
    (j : ℕ) (hj : j < searchHorizon n) :
    ∃ xs, (rows S g p x)[j]? = some xs ∧ (xs.map Prod.fst).Nodup ∧
      ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ xs ↔
        e ∈ S.net n (CandidateNet.fit F x) g p (j+1) ∧ v = Degree.covariance (CandidateNet.fit F x) e := by
  let y : Args ℓ := ⟨CandidateNet.fit F x,p,S.radius,S.separation,1⟩
  let z := y.atLevel (j+1)
  have hr : 0 ≤ z.D*z.s := by
    change 0 ≤ S.separation * (1 / 2^(j+1))
    exact mul_nonneg (zero_le_one.trans S.diameter) (by positivity)
  have h := canonical_spec n (F.weak/2) F.strong B g hr
  refine ⟨_,canonical_at n (F.weak/2) F.strong B g y hj,h.1,?_⟩
  intro e v
  rw [Setup.net,spacing,← one_div]
  exact h.2 e v

theorem mem_rows (S : Setup F B) (g : Given) (p : CandidateNet.Info) (x : Graph n)
    (j : ℕ) (e : Triple ℓ) (v : ℝ) :
    (j,e,v) ∈ tag 1 (rows S g p x) ↔
      j ∈ Icc 1 (searchHorizon n) ∧ e ∈ S.net n (CandidateNet.fit F x) g p j ∧
        v = Degree.covariance (CandidateNet.fit F x) e := by
  rw [mem_tag, rows_length S, mem_Icc]
  constructor
  · rintro ⟨t,ht,he,xs,hx,hi⟩
    obtain ⟨ys,hy,_,hh⟩ := rows_spec S g p x t ht
    have hxy : xs = ys := Option.some.inj (hx.symm.trans hy)
    subst ys
    rw [show j = t + 1 by omega]
    exact ⟨by omega,(hh _ _).mp hi⟩
  · rintro ⟨hj,hh⟩
    obtain ⟨xs,hx,_,hi⟩ := rows_spec S g p x (j-1) (by omega)
    exact ⟨j-1,by omega,by omega,xs,hx,(hi _ _).mpr (by rwa [show j-1+1 = j by omega])⟩

end GraphClustering.UniformCandidate
