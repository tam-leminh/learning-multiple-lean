module

public import TrialCostInverse
public import TrialBase

/-! The observable probe history stores each new queried vector for reuse. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialCost

open Probe ContinuousLinearMap InnerProductSpace Real
open scoped RealInnerProductSpace

variable {X : Type} {S T : Set (X → ℝ)} {n p k a b c : ℕ}
  {u v : X → E n} {M : X → Rect n p} {H : X → Op n} {f : X → ℝ}
variable {s : X → Hist n p} {v₀ : X → E p} {i : ℕ}


structure History (S : Set (X → ℝ)) (s : X → Hist n p) : Prop where
  w : ∀ i, Vec S 0 (fun x => W (s x) i)
  q : ∀ i, Vec S 0 (fun x => Q (s x) i)
  a : ∀ i, Vec S 0 (fun x => A (s x) i)

theorem History.weaken (hs : History S s) (h : S ⊆ T) : History T s :=
  ⟨fun i => (hs.w i).weaken h,fun i => (hs.q i).weaken h,fun i => (hs.a i).weaken h⟩

theorem vec_update {w : X → ℕ → E n} (hw : ∀ l, Vec S 0 (fun x => w x l))
    (hu : Vec S 0 u) (i j : ℕ) :
    Vec S 0 (fun x => Function.update (w x) i (u x) j) := by
  by_cases he : j = i
  · simpa only [he,Function.update_self] using hu
  simp only [Function.update_of_ne he]
  exact hw j

theorem History.left (hs : History S s) (hi : i ≤ n) :
    Mat S (n*2+1) (fun x => leftP i (s x)) :=
  fun j k => (mat_cut (w := fun x => W (s x)) (k := i) (fun l _ => hs.w l) j k).mono (by omega)

theorem History.right (hs : History S s) (hi : i < n) :
    Mat S (n*2+1) (fun x => rightP i (s x)) :=
  fun j k => (mat_cut (w := fun x => Q (s x)) (k := i+1) (fun l _ => hs.q l) j k).mono (by omega)

theorem History.init (hv : Vec S 0 v₀) : History S (fun x => initial (n := n) (v₀ x)) :=
  ⟨fun _ => Vec.const S 0,vec_update (w := fun _ => 0) (fun _ => Vec.const S 0) hv 0,
    fun _ => Vec.const S 0⟩

def actCost (n p : ℕ) := dot n (0+dot p 0 0+1) (n*2+1)
def turnCost (n p : ℕ) := normCost n (dot n (dot n (actCost n p) 0) (n*2+1)) (n*2+1)
def rowCost (n p : ℕ) := normCost p (dot p (0+dot n 0 0+1) (n*2+1)) (n*2+1)
def stepCost (n p : ℕ) := n*actCost n p + n*turnCost n p + p*rowCost n p

theorem History.column (hs : History S s) (hH : Mat S 0 H) (hM : Mat S 0 M) (hi : i < n) :
    ∃ T, Run S (n*actCost n p + n*turnCost n p) T ∧
      History T (fun x => Probe.column (H x) (M x) i (s x) 0) := by
  have hl := hs.left hi.le
  let a (x : X) := act i (s x) (M x (Q (s x) i))
  have ha : Vec S (actCost n p) a :=
    hl.apply (Vec.smul (Can.const S (√n)⁻¹) (hM.apply (hs.q i)))
  have hw : Vec S (turnCost n p) (fun x => turn i (s x) (a x) (H x)) :=
    (hl.apply (hH.apply ha)).normal (w := fun x => W (s x)) (k := i) hl
  obtain ⟨U,hu,hau⟩ := ha.store
  obtain ⟨V,hv,hwv⟩ := hw.store
  obtain ⟨T,ht,hut,hvt⟩ := hu.append hv hu.inputs
  have h := hs.weaken ht.inputs
  refine ⟨T,ht,?_⟩
  simp only [Probe.column,zero_add]
  exact ⟨vec_update h.w (hwv.weaken hvt) i,h.q,vec_update h.a (hau.weaken hut) i⟩

theorem History.row (hs : History S s) (hM : Mat S 0 M) (hi : i < n) :
    ∃ T, Run S (p*rowCost n p) T ∧ History T (fun x => Probe.row (M x) i (s x) 0) := by
  have hr := hs.right hi
  let b (x : X) := respond i (s x) (adjoint (M x) (W (s x) i))
  have hb : Vec S (rowCost n p) (fun x => advance i (s x) (b x)) :=
    (hr.apply (Vec.smul (Can.const S (√p)⁻¹) (hM.adj.apply (hs.w i)))).normal
      (w := fun x => Q (s x)) (k := i+1) hr
  obtain ⟨T,ht,hbt⟩ := hb.store
  have h := hs.weaken ht.inputs
  refine ⟨T,ht,?_⟩
  simp only [Probe.row,zero_add]
  exact ⟨h.w,vec_update h.q hbt (i+1),h.a⟩

theorem history_step (hs : History S s) (hH : Mat S 0 H) (hM : Mat S 0 M) (hi : i < n) :
    ∃ T, Run S (stepCost n p) T ∧
      History T (fun x => Probe.row (M x) i (Probe.column (H x) (M x) i (s x) 0) 0) := by
  obtain ⟨U,hu,h⟩ := hs.column hH hM hi
  obtain ⟨V,hv,hv'⟩ := h.row (hM.weaken hu.inputs) hi
  obtain ⟨T,ht,_,hvt⟩ := hu.append hv (Set.Subset.refl U)
  exact ⟨T,ht,hv'.weaken hvt⟩

theorem history_run (hv : Vec S 0 v₀) (hH : Mat S 0 H) (hM : Mat S 0 M) (hi : i ≤ n) :
    ∃ T, Run S (i*stepCost n p) T ∧
      History T (fun x => Probe.run (H x) (M x) (v₀ x) i) := by
  induction i with
  | zero =>
    rw [zero_mul]
    exact ⟨_,.nil,History.init (hv.weaken Set.subset_union_left)⟩
  | succ i ih =>
    obtain ⟨U,hu,h⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨V,hv,hv'⟩ := history_step h (hH.weaken hu.inputs) (hM.weaken hu.inputs) hi
    obtain ⟨T,ht,_,hvt⟩ := hu.append hv (Set.Subset.refl U)
    rw [Nat.succ_mul]
    simp only [Probe.run]
    exact ⟨T,ht,hv'.weaken hvt⟩

theorem Run.can (h : Run S a T) (hf : Can T b f) : Can S (a+b) f := by
  obtain ⟨U,hu,_,hf⟩ := h.extend hf (Set.Subset.refl T)
  exact ⟨U,hu,hf⟩

def valueCost (n : ℕ) :=
  0 + (dot n 0 (dot n 0 0) + (n*(dot n (dot n (n*2+1) 0) (n*2+1)+1) + 0 + 1) + 1) + 1

theorem score_value {z : X → Hist n p} (hs : History S s) (hz : History S z)
    (hH : Mat S 0 H) (hi : i < n) :
    Can S (valueCost n) (fun x => score (H x) i (s x) (z x)) := by
  have hl := hs.left hi.le
  have ht := (hl.mul (hH.mul hl)).trace
  have hd := (hz.a i).inner (hH.apply (hz.a i))
  exact (Can.const S (ratio n p)).mul (hd.sub (ht.div (Can.const S n)))

def scoreCost (n p : ℕ) := n*stepCost n p + valueCost n

theorem score_run (hv : Vec S 0 v₀) (hH : Mat S 0 H) (hM : Mat S 0 M) (hi : i < n) :
    Can S (scoreCost n p) (fun x => score (H x) i
      (Probe.run (H x) (M x) (v₀ x) i) (Probe.run (H x) (M x) (v₀ x) (i+1))) := by
  obtain ⟨U,hu,h⟩ := history_run hv hH hM hi.le
  obtain ⟨V,hv,hv'⟩ := history_step h (hH.weaken hu.inputs) (hM.weaken hu.inputs) hi
  obtain ⟨T,ht,hut,hvt⟩ := hu.append hv (Set.Subset.refl U)
  rw [← Nat.succ_mul] at ht
  simp only [Probe.run]
  exact (ht.pad (Nat.mul_le_mul_right _ hi)).can
    (score_value (h.weaken hut) (hv'.weaken hvt) (hH.weaken ht.inputs) hi)

end GraphClustering.TrialCost
end
