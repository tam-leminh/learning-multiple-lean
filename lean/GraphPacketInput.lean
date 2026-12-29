module

public import GraphPacketCode
public import GraphSweep
public import GraphBitLookup
public import PathColorCircuitResult

/-! Input wires for each candidate and the unnormalized path matrix. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace GraphClustering.GraphPacket

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle Cycle.Compute
open GraphSample GraphSample.BitPosterior

variable {ℓ m n p K P : ℕ} [NeZero ℓ] {F : Classes ℓ} {B : ℝ} {Ω : Type}

abbrev Seeds (m n K : ℕ) (B : ℝ) :=
  Fin m → Path.Color.Bits n (Path.Basis.walkCutoff n B) (n^K) n

structure Input (ℓ m n p K : ℕ) (B : ℝ) where
  Y : GraphSample.Data m n p
  bits : BitPosterior.Bits m n
  z : Seeds m n K B
  e : Triple ℓ

/-- The candidate is a packet from the sweep. The only other wires are observed
entries, the previously computed fit and independent auxiliary and color bits. -/
inductive Wire (ℓ m n p K : ℕ) (B : ℝ)
  | graph (r : Fin m) (ij : Edge n)
  | weight (r : Fin m) (i : Fin ℓ)
  | rate (r : Fin m) (i : Fin ℓ)
  | feature (r : Fin m) (i : Fin n) (j : Fin p)
  | aux (r : Fin m) (i : Fin n) (l : Fin (Path.Color.width (n^3)))
  | color (r : Fin m) (k : Fin (Path.Basis.walkCutoff n B)) (i : Fin (n^K))
      (v : Fin n) (t : Fin n) (l : Fin (Path.Color.width (k.val+1)))
  | q (i : Fin ℓ)
  | h (i : Fin ℓ)
  | t

def Input.wires (u : Input ℓ m n p K B) (f : Fin m → Param ℓ) : Wire ℓ m n p K B → ℝ
  | .graph r ij => Path.bit (u.Y.1 r ij)
  | .weight r i => (f r).1 i
  | .rate r i => (f r).2 i
  | .feature r i j => (u.Y.2 r).ofLp (i,j)
  | .aux r i l => Path.Color.bit (u.bits r i l)
  | .color r k i v t l => Path.Color.bit (u.z r k i v t l)
  | .q i => u.e.1 i
  | .h i => u.e.2.1 i
  | .t => u.e.2.2

def Input.source (F : Classes ℓ) (u : Input ℓ m n p K B) :=
  u.wires (fun r => CandidateNet.fit F (u.Y.1 r))

def Input.obs (F : Classes ℓ) (u : Input ℓ m n p K B) :=
  BitPosterior.complete F (u.Y,u.bits)

def Input.colors (u : Input ℓ m n p K B) : Fin m → GraphApprox.Colors n B (n^K) :=
  fun r => Path.Color.bitDraws (u.z r)

def Input.raw (F : Classes ℓ) (u : Input ℓ m n p K B) (r : Fin m) :=
  GraphApprox.rawMatrix F B (u.colors r) ((u.obs F).1 r).1 ((u.obs F).1 r).2 u.e

def Input.scale (F : Classes ℓ) (u : Input ℓ m n p K B) (r : Fin m) := Path.Z (u.raw F r)

def Input.good (F : Classes ℓ) (u : Input ℓ m n p K B) : Prop := ∀ r, 0 < u.scale F r

def Input.value (F : Classes ℓ) (u : Input ℓ m n p K B) (j : ℕ) :=
  GraphApprox.value F B u.colors (u.obs F).1 j u.e (u.obs F).2

variable {U : Ω → Input ℓ m n p K B} {S : Set (Ω → ℝ)}

def regs (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) : Set (Ω → ℝ) :=
  inputs (fun w => (U w).source F)

theorem wire (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (i : Wire ℓ m n p K B) :
    (fun w => (U w).source F i) ∈ regs F U := ⟨i,rfl⟩

theorem prep (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (hn : 0 < n) :
    ∃ T, Run (regs F U) (m * BitPosterior.work F n) 0 T ∧
      ∀ r : Fin m, (∀ v i, (fun w =>
        posterior (CandidateNet.fit F ((U w).Y.1 r))
          (pathDegree ((U w).Y.1 r) v) i) ∈ T) ∧
      (∀ v t, (fun w => Path.centered (data F ((U w).Y.1 r) ((U w).bits r)) v t) ∈ T) := by
  obtain ⟨T,ht,_,hh⟩ := program_all (F := F) (S := regs F U)
    (G := fun w => (U w).Y.1) (Z := fun w => (U w).bits) hn
    (fun r => ⟨fun i => wire F U (.weight r i),fun i => wire F U (.rate r i)⟩)
    (fun r ij => wire F U (.graph r ij)) (fun r v l => wire F U (.aux r v l))
  exact ⟨T,ht,fun r => ⟨fun v i => (hh r).2.1 v (.endpoint i),(hh r).2.2⟩⟩

omit [NeZero ℓ] in
theorem avg_fits {η : Ω → Param ℓ} {e : Ω → Fin ℓ → ℝ} {k : Ω → ℕ}
    (hp : ∀ i, (fun w => posterior (η w) (k w) i) ∈ S)
    (he : ∀ i, (fun w => e w i) ∈ S) :
    Fits S (ℓ*2) (fun w => Degree.avg (η w) (e w) (k w)) := by
  have h := Fits.sum_univ (fun i w => posterior (η w) (k w) i * e w i)
    (fun i => (Fits.input (hp i)).mul (Fits.input (he i)))
  rw [Fintype.card_fin] at h
  exact h

def rawCost (F : Classes ℓ) (m n P : ℕ) :=
  m * BitPosterior.work F n + (ℓ*2 + ((ℓ*2 + 29*n^P + 1) + ℓ*2 + 1) + 1)

theorem raw_fits (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P)
    (r : Fin m) (v t : Fin n) :
    Fits (regs F U) (rawCost F m n P) (fun w => (U w).raw F r v t) := by
  obtain ⟨T,hT,ht⟩ := prep F U hn
  let η := fun w => CandidateNet.fit F ((U w).Y.1 r)
  let k := fun v w => pathDegree ((U w).Y.1 r) v
  have hg : Fits T (ℓ*2) (fun w => if v = t then Degree.avg (η w) (U w).e.1 (k v w) else 0) := by
    by_cases he : v = t
    · simp only [he,↓reduceIte]
      exact avg_fits ((ht r).1 t) (fun i => hT.inputs (wire F U (.q i)))
    simp only [ite_eq_right he]
    exact (Fits.const T 0).mono (Nat.zero_le _)
  have hh (v : Fin n) : Fits T (ℓ*2)
      (fun w => Degree.avg (η w) (U w).e.2.1 (k v w)) :=
    avg_fits ((ht r).1 v) (fun i => hT.inputs (wire F U (.h i)))
  have hc := hp.circuit (S := T) (d := fun w => data F ((U w).Y.1 r) ((U w).bits r))
    (t := fun w => (U w).e.2.2) (z := fun w => (U w).z r) (ht r).2
    (fun a i j u l => hT.inputs (wire F U (.color r a i j u l))) (hT.inputs (wire F U .t))
  have hA := (hc.get (v,t)).mono ((Nat.le_add_left _ _).trans hp.cost)
  have hr := hg.add (((hh v).mul hA).mul (hh t))
  obtain ⟨W,hW,_,hw⟩ := hT.extend hr (Set.Subset.refl _)
  exact ⟨W,hW,hw⟩

theorem raw_symm (F : Classes ℓ) (u : Input ℓ m n p K B) (r : Fin m) :
    (u.raw F r).IsSymm := Path.Approx.raw_symm _ _ _

def scaleCost (F : Classes ℓ) (m n P : ℕ) :=
  n*(n*(2*(rawCost F m n P + 1)+1)+1)+1

theorem scale_fits (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P)
    (r : Fin m) :
    Fits (regs F U) (scaleCost F m n P) (fun w => (U w).scale F r) := by
  have h := Fits.sum_univ (fun i w => ∑ j, (U w).raw F r i j ^ 2)
    (fun i => Fits.sum_univ (fun j w => (U w).raw F r i j ^ 2)
      (fun j => (raw_fits F U hn hp r i j).pow 2))
  rw [Fintype.card_fin] at h
  refine (h.div (Fits.const _ (n:ℝ)) (fun _ => by positivity)).congr ?_
  intro w
  rw [Input.scale,Path.Z,Path.trace_sq _ (raw_symm F _ _)]

def normCost (F : Classes ℓ) (m n P : ℕ) :=
  scaleCost F m n P + n*n*(rawCost F m n P + 1)

theorem normalized_fits (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P)
    (hu : ∀ w, (U w).good F) (r : Fin m) :
    FitsAll (regs F U) (normCost F m n P) 1
      (fun a : Fin n × Fin n => fun w => Path.normalized ((U w).raw F r) a.1 a.2) := by
  rw [normCost,show n*n = Fintype.card (Fin n × Fin n) by simp]
  refine fitsAll_sqrt (scale_fits F U hn hp r) (fun w => (hu w r).le) _ ?_
  intro a
  have hf := (raw_fits F U hn hp r a.1 a.2).weaken
    (Set.subset_insert (fun w => Real.sqrt ((U w).scale F r)) (regs F U))
  refine (hf.div (Fits.input (Set.mem_insert _ _))
    (fun w => (Real.sqrt_pos_of_pos (hu w r)).ne')).congr ?_
  intro w
  rw [Path.normalized,Matrix.smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]
  rfl

end GraphClustering.GraphPacket
end
