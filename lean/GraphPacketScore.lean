module

public import GraphPacketInput
public import Lemma31

/-! Evaluation of all normalized corrected cycle scores on the branch with positive normalizations. -/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical
namespace GraphClustering.GraphPacket

open Degree LocalLaw CandidateNet Inference Cube Replicate GraphClustering.Cycle Cycle.Compute
open GraphSample GraphSample.BitPosterior

variable {ℓ m n p K P : ℕ} [NeZero ℓ] {F : Classes ℓ} {B : ℝ} {Ω : Type}

theorem weighted_fits {M : ℕ} {T : Set (Ω → ℝ)} (H : Ω → Path.Mat n)
    (A : Ω → Matrix (Fin n) (Fin p) ℝ)
    (h : ∀ k : Fin M, (fun x => cycle (k.val+1) (H x) (A x)) ∈ T) :
    Fits T (M*2) (fun x => weightedScore M (fun _ => 1) (H x) (A x)) := by
  have hu : (Icc 3 M).card ≤ M := by rw [Nat.card_Icc]; omega
  refine (Fits.sum (Icc 3 M)
    (fun k x => 1 / (2*(k:ℝ)) * cycle k (H x) (A x)) (b := 1) ?_).mono
      (Nat.mul_le_mul_right 2 hu)
  intro k hk
  obtain ⟨hl,hr⟩ := mem_Icc.mp hk
  have he := h ⟨k-1,by omega⟩
  simp only [show k-1+1 = k by omega] at he
  exact (Fits.const T _).mul (Fits.input he)

def studyCost (F : Classes ℓ) (m n p P M : ℕ) :=
  normCost F m n P + (2*(n+p+M)+10)^42 + M*2

def Input.study (F : Classes ℓ) (u : Input ℓ m n p K B) (M : ℕ) (r : Fin m) :=
  weightedScore M (fun _ => 1) (Path.normalized (u.raw F r)) (noiseMatrix (u.Y.2 r).ofLp)

theorem study_fits (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P)
    (hu : ∀ w, (U w).good F) (M : ℕ) (r : Fin m) :
    ∃ T, Run (regs F U) (studyCost F m n p P M) 2 T ∧
      (fun w => (U w).study F M r) ∈ T := by
  obtain ⟨T,hT,ht⟩ := normalized_fits F U hn hp hu r
  let H := fun w => Path.normalized ((U w).raw F r)
  let A := fun w => noiseMatrix ((U w).Y.2 r).ofLp
  have hc := cycles_from_entries (S := T) M H A
    (fun w => Path.normalized_symm (raw_symm F _ _))
    (fun i j => ht (i,j)) (fun i j => hT.inputs (wire F U (.feature r i j)))
  simp only [Fintype.card_fin] at hc
  obtain ⟨W,hW,_,hw⟩ := hT.extendAll hc (Set.Subset.refl _)
  obtain ⟨V,hV,_,hv⟩ := hW.extend (weighted_fits H A hw) (Set.Subset.refl _)
  exact ⟨V,hV,hv⟩

def scoreCost (F : Classes ℓ) (m n p P M : ℕ) :=
  m * studyCost F m n p P M + m

theorem score_fits (F : Classes ℓ) (U : Ω → Input ℓ m n p K B) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P)
    (hu : ∀ w, (U w).good F) (j : ℕ) :
    FitsAll (regs F U) (scoreCost F m n p P (4^j)) (m*2)
      (fun _ : Unit => fun w => (U w).value F j) := by
  have hall (s : Finset (Fin m)) :
      ∃ T, Run (regs F U) (s.card * studyCost F m n p P (4^j)) (s.card*2) T ∧
      ∀ r ∈ s, (fun w => (U w).study F (4^j) r) ∈ T := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨_,by rw [card_empty,zero_mul,zero_mul]; exact .nil,by simp⟩
    | @insert r s hr ih =>
      obtain ⟨T,hT,ht⟩ := ih
      obtain ⟨W,hW,hw⟩ := study_fits F U hn hp hu (4^j) r
      obtain ⟨V,hV,htv,hwv⟩ := hT.append hW hT.inputs
      rw [card_insert_of_notMem hr,Nat.succ_mul,Nat.succ_mul]
      refine ⟨V,hV,?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact hwv hw
      exact htv (ht i hi)
  obtain ⟨T,hT,ht⟩ := hall univ
  rw [card_univ,Fintype.card_fin] at hT
  have hs := Fits.sum_univ (fun i w => (U w).study F (4^j) i)
    (fun i => Fits.input (ht i (mem_univ _)))
  rw [Fintype.card_fin,zero_add,mul_one] at hs
  have he : Fits T m (fun w => (U w).value F j) := by
    refine hs.congr ?_
    intro w
    unfold Input.value GraphApprox.value Replicate.score
    simp only [entries_operator]
    rfl
  obtain ⟨V,hV,_,hv⟩ := hT.extend he (Set.Subset.refl _)
  exact ⟨V,hV,fun _ => hv⟩

def cost (F : Classes ℓ) (m n p P M : ℕ) :=
  4 * (m * scaleCost F m n P + (scoreCost F m n p P M + m*2)) + 8*m + 8

theorem packet (F : Classes ℓ) (m p : ℕ) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) K P) (j : ℕ) :
    ∃ c : Guarded (Wire ℓ m n p K B) m, c.cost ≤ cost F m n p P (4^j) ∧
      ∀ u : Input ℓ m n p K B, c.safe (u.source F) ∧
        c.eval (u.source F) = if u.good F then some (u.value F j) else none := by
  have hz := FitsAll.of_fits (fun r (u : Input ℓ m n p K B) => u.scale F r)
    (scale_fits F id hn hp)
  rw [Fintype.card_fin] at hz
  obtain ⟨c,hc,he⟩ := compile_guarded (x := Input.source F) (v := fun u => u.value F j) hz
    (score_fits F (fun u : {u : Input ℓ m n p K B // u.good F} => u.val)
      hn hp (fun w => w.property) j)
  refine ⟨c,hc,fun u => ⟨(he u).1,?_⟩⟩
  rw [(he u).2]
  unfold Input.good
  by_cases hu : ∀ r, 0 < u.scale F r
  · rw [ite_eq_left hu, ite_eq_left hu]
  rw [ite_eq_right hu, ite_eq_right hu]

end GraphClustering.GraphPacket
end
