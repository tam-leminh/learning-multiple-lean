module

public import TrialCostInput

/-! Joint evaluation of the guards, score comparisons and ordered first-success rule. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

open Degree LocalLaw Inference GraphSample TrialSearch Probe Real
open scoped RealInnerProductSpace
variable {ℓ n p k P : ℕ} [NeZero ℓ] {B : ℝ} {F : Classes ℓ}
open Replicate
variable {X : Type} {U : X → GraphPacket.Input ℓ 1 n p k B}


def normalCost (F : Classes ℓ) (n P : ℕ) :=
  GraphPacket.scaleCost F 1 n P + 1 + 1 + GraphPacket.rawCost F 1 n P + 1

def matrixAt (F : Classes ℓ) (u : GraphPacket.Input ℓ 1 n p k B) :=
  operator (Path.normalized (u.raw F 0))

theorem symm_matrixAt (F : Classes ℓ) (u : GraphPacket.Input ℓ 1 n p k B) :
    Probe.Sym (matrixAt F u) :=
  symm_operator (Path.normalized_symm (GraphPacket.raw_symm F u 0))

theorem normal_registers (F : Classes ℓ) (U : X → GraphPacket.Input ℓ 1 n p k B)
    (hn : 0 < n) (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) k P) :
    Mat (GraphPacket.regs F U) (normalCost F n P) (fun w => matrixAt F (U w)) := by
  intro i j
  have hz := (Can.ofFits (GraphPacket.scale_fits F U hn hp 0)).root.inv
  have hr := Can.ofFits (GraphPacket.raw_fits F U hn hp 0 i j)
  refine (hz.mul hr).congr (fun w => ?_)
  simp only [matrixAt,← entry_coord,entries_operator,GraphPacket.Input.scale,
    Path.normalized,Matrix.smul_apply,smul_eq_mul]

def fourthCost (n : ℕ) := n * (dot n (dot n 0 0) (dot n 0 0)+1)

theorem fourth_trace {S : Set (X → ℝ)} {A : X → Path.Mat n}
    (h : Mat S 0 (fun w => operator (A w))) :
    Can S (fourthCost n) (fun w => ((A w)^4).trace) := by
  have hh := h.mul h
  refine (hh.mul hh).trace.congr fun w => ?_
  simp only [← trace_operator_pow,fourth_sq,pow_two]

def tick (F : Classes ℓ) (B₁ B K Λ r : ℝ) (t : Params) (j : Slot ℓ n)
    (w : Sample ℓ n p k B) : Prop :=
  let u := trial F j w
  keep F B₁ (fit F w) j.2 ∧ 1/2 ≤ u.scale F 0 ∧
    ((Path.normalized (u.raw F 0))^4).trace ≤ K*n ∧
    accepts t r (matrixAt F u) (w.2.2.2.2 j) (attenuated (level Λ j.1) (w.1.2 0) w.2.2.2.1)

def tickCost (F : Classes ℓ) (n p P : ℕ) :=
  trialCost F n + n*n*normalCost F n P + n*p*3 +
    (keyCost F n + (0 + GraphPacket.scaleCost F 1 n P + 1 +
    (fourthCost n + 0 + 1 + acceptCost n p + 1) + 1) + 1)

theorem test_tick (F : Classes ℓ) (B₁ K Λ r : ℝ) (t : Params) (j : Slot ℓ n)
    (hn : 0 < n) (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) k P)
    (ht : steps t n r ≤ n) :
    Test (regs F n p k B) (tickCost F n p P) (tick F B₁ B K Λ r t j) := by
  let U : Sample ℓ n p k B → GraphPacket.Input ℓ 1 n p k B := trial F j
  obtain ⟨T,hT,hUT⟩ := trial_registers (p := p) (k := k) (B := B) F hn j
  obtain ⟨V,hV,hV'⟩ := (normal_registers F U hn hp).store
  obtain ⟨W,hW,hTW,hVW⟩ := hT.append hV hUT
  obtain ⟨Z,hZ,hZ'⟩ := (attenuation (p := p) (k := k) (B := B) F (level Λ j.1)).store
  obtain ⟨S,hS,hWS,hZS⟩ := hW.append hZ hW.inputs
  have hm := hV'.weaken (hVW.trans hWS)
  have h₁ : Test S (keyCost F n) (fun w => keep F B₁ (fit F w) j.2) :=
    (table F hn (fun ξ => if keep F B₁ ξ j.2 then 1 else 0)).weaken hS.inputs
  have hz := (Can.ofFits (GraphPacket.scale_fits F U hn hp 0)).weaken
    (hUT.trans (hTW.trans hWS))
  have h₂ := Test.le (Can.const S (1/2)) hz
  have h₃ := Test.le (fourth_trace (A := fun w => Path.normalized ((U w).raw F 0)) hm)
    (Can.const S (K*n))
  have h₄ := test_accepts ((direction F j).weaken hS.inputs) hm (hZ'.weaken hZS)
    (fun w => symm_matrixAt F (U w)) t r ht
  exact hS.can (h₁.and (h₂.and (h₃.and h₄)))

theorem ordered {ι : Type} {a b : ℕ} {S : Set (X → ℝ)}
    (R : Option ι → X → ℝ) (q : ι → X → Prop) (s : List ι)
    (hr : ∀ j, Can S a (R j)) (hq : ∀ i, Test S b (q i)) :
    Can S (a+s.length*(b+a+1)) (fun w => R (s.find? fun j => decide (q j w)) w) := by
  induction s with
  | nil => simp only [List.length_nil,zero_mul,add_zero,List.find?_nil]; exact hr none
  | cons j s ih =>
    rw [List.length_cons,Nat.succ_mul,
      show a + (s.length*(b+a+1)+(b+a+1)) = b+(a+s.length*(b+a+1))+a+1 by omega]
    refine ((hq j).choose (hr (some j)) ih).congr fun w => ?_
    by_cases h : q j w <;> simp [h]

def slotCount (ℓ n : ℕ) := (n+1)*((2*n+1)^ℓ*(2*n+1)^ℓ*2*(n+1))

theorem order_length (ℓ n : ℕ) : (TrialSearch.order ℓ n).length = slotCount ℓ n := by
  simp [TrialSearch.order,List.length_flatMap,slotCount,Nat.mul_assoc]

theorem slot_count (ℓ n : ℕ) : Fintype.card (Slot ℓ n) = slotCount ℓ n := by
  simp [Slot,slotCount,Nat.mul_assoc]

def searchCost (F : Classes ℓ) (n p P : ℕ) :=
  keyCost F n + slotCount ℓ n * (tickCost F n p P + keyCost F n + 1)

theorem estimate (F : Classes ℓ) (B₁ K Λ r : ℝ) (t : Params) (hn : 0 < n)
    (hp : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) k P)
    (ht : steps t n r ≤ n) :
    Can (regs F n p k B) (searchCost F n p P)
      (fun w => estimator F B₁ B K Λ r t w.1 w.2) := by
  let R (j : Option (Slot ℓ n)) (ξ : Param ℓ) :=
    ShortSearch.clip (j.elim 0 fun i => Degree.covariance ξ (candidate ξ i.2))
  have hr (j : Option (Slot ℓ n)) := table (p := p) (k := k) (B := B) F hn (R j)
  have hq (j : Slot ℓ n) := test_tick (p := p) F B₁ K Λ r t j hn hp ht
  have h := ordered _ _ (TrialSearch.order ℓ n) hr hq
  rw [order_length] at h
  exact h

end GraphClustering.TrialCost
end
