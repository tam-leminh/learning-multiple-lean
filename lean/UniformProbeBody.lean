module

public import UniformProbeStep

/-! The score writes agree with the accumulated probe history at every
prefix of the run. In particular no previously written score is changed. -/

@[expose] public section
namespace GraphClustering.UniformProbe
open Probe (E Op Rect)
open TrialSearch (start)
variable {n p : ℕ}

noncomputable def value (K : Op n) (x : E p) (X : Rect n p) (i : ℕ) :=
  Probe.score K i (Probe.run K X (start x) i) (Probe.run K X (start x) (i+1))

noncomputable def registers (K : Op n) (x : E p) (X : Rect n p) (i : ℕ) :=
  (body n p).process (entries K) (row x) (entries X) i

theorem registers_ok (K : Op n) (x : E p) (X : Rect n p) (k : ℕ) (hk : k ≤ n) :
    Agrees (registers K x X k) (Probe.run K X (start x) k) ∧
      ∀ j : Fin n, j.val < k → (registers K x X k).scores j = value K x X j.val := by
  induction k with
  | zero =>
    have he : evalRow (row x) (body n p).seed = row (start x) :=
      funext fun j => (seed_ok x j).value
    rw [registers,Body.process,he,Probe.run]
    exact ⟨init_agrees _ _,by intros; omega⟩
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    obtain ⟨ha,hb⟩ := ih (Nat.le_of_succ_le hk)
    have h := round_ok K X ha i
    have ho : registers K x X (k+1) =
        (round p i).next (entries K) (entries X) (registers K x X k) i := by
      rw [registers,Body.process]
      dsimp only
      rw [dite_eq_left (show k < n from hk)]
      rfl
    rw [ho]
    refine ⟨h.2.1,?_⟩
    intro j hj
    rw [h.2.2]
    by_cases he : j = i
    · subst j
      rw [Function.update_self]
      rfl
    rw [Function.update_of_ne he]
    exact hb j (by have := mt (@Fin.ext n j i) he; change j.val ≠ k at this; omega)

theorem body_safe (K : Op n) (x : E p) (X : Rect n p) :
    (body n p).safe (entries K) (row x) (entries X) :=
  ⟨fun j => (seed_ok x j).safe,fun i =>
    (round_ok K X (registers_ok K x X i.val i.isLt.le).1 i).1⟩

theorem scores_eq (K : Op n) (x : E p) (X : Rect n p) (j : Fin n) :
    ((body n p).process (entries K) (row x) (entries X) n).scores j = value K x X j.val :=
  (registers_ok K x X n le_rfl).2 j j.isLt

end GraphClustering.UniformProbe
