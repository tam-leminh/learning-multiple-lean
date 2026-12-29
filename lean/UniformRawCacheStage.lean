module

public import UniformRawCachePass

/-! Centering and matrix assembly with explicit reads of stored weights. -/

@[expose] public section
noncomputable section
namespace GraphClustering.UniformRaw.Cache

open Degree UniformDyadic GraphSample Inference
variable {ℓ n : ℕ}

structure Inputs (n : ℕ) where
  center : Path.Mat n
  g : Fin n → ℝ
  h : Fin n → ℝ

variable (S : Stage ℓ n) (F : Classes ℓ) (g : Graph n) (z : BitPosterior.Words n)
    (e : Triple ℓ)

def setup : Step (Inputs n) :=
  next (posterior S.pass F g z) fun t =>
  next (scalar (auxInput t.1 0) S.mean) fun μ =>
  next (buffer fun v : Fin n => buffer fun w : Fin n =>
    scalar ![Path.bit (g (v,w)), Path.bit (g (w,v)), μ,
      t.2 v .propensity, t.2 w .propensity] S.entry) fun W =>
  let endpoint := fun (u : Fin ℓ → ℝ) => buffer fun v : Fin n =>
    scalar (Sum.elim (fun i => t.2 v (.endpoint i)) u) S.weight
  next (endpoint e.1) fun G =>
  next (endpoint e.2.1) fun H =>
  done ⟨Matrix.of W,G,H⟩

def prepared : Inputs n :=
  ⟨S.matrix F g z, S.weightVec F g z e.1, S.weightVec F g z e.2.1⟩

theorem setup_value : (setup S F g z e).value = prepared S F g z e := by
  simp only [setup,next_value,posterior_value,buffer_value,scalar,done]
  rfl

theorem setup_safe {A : Path.Mat n} (h : S.Safe F g z e A) : (setup S F g z e).safe := by
  simp only [setup,next_safe,posterior_value,buffer_safe,scalar,done]
  exact ⟨posterior_safe _ _ _ _ h.1,h.2.1,fun v w => ((h.2.2 v).2.2 w).1,
    fun v => (h.2.2 v).1,fun v => (h.2.2 v).2.1,trivial⟩

def merge (S : Stage ℓ n) (t : Inputs n) (A : Path.Mat n) : Step (Path.Mat n) :=
  next (buffer fun v : Fin n => buffer fun w : Fin n =>
    scalar ![t.g v,t.h v,A v w,t.h w] (S.join v w)) fun M => done (Matrix.of M)

variable (A : Path.Mat n)

theorem merge_value :
    (merge S (prepared S F g z e) A).value = S.raw F g z e A := by
  simp only [merge,next_value,buffer_value,scalar,done]
  rfl

theorem merge_safe (h : S.Safe F g z e A) : (merge S (prepared S F g z e) A).safe := by
  simp only [merge,next_safe,buffer_safe,scalar,done]
  exact ⟨fun v w => ((h.2.2 v).2.2 w).2,trivial⟩

theorem stage_work (t : Inputs n) :
    (setup S F g z e).work + (merge S t A).work = S.work := by
  simp only [setup,merge,next_work,posterior_work,buffer_work,scalar,done,Stage.work,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

def finish (P : Normalize n) (A : Path.Mat n) : Step (Output n) :=
  next (scalar (fun ij => A ij.1 ij.2) P.scale) fun scale =>
  next (scalar (fun _ => scale) P.root) fun inv =>
  next (buffer fun v : Fin n => buffer fun w : Fin n =>
    scalar ![inv,A v w] P.product) fun M =>
  done ⟨A,scale,Matrix.of M⟩

variable (P : Normalize n)

theorem finish_value : (finish P A).value = P.run A := by
  simp only [finish,next_value,buffer_value,scalar,done]
  rfl

theorem finish_safe (h : P.Safe A) : (finish P A).safe := by
  simp only [finish,next_safe,buffer_safe,scalar,done]
  exact ⟨h.1,h.2.1,h.2.2,trivial⟩

theorem finish_work : (finish P A).work = P.work := by
  simp only [finish,next_work,buffer_work,scalar,done,Normalize.work,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  ring

end GraphClustering.UniformRaw.Cache
end
