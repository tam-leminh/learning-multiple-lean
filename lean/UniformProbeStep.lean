module

public import UniformProbeRound

/-! Soundness of one round for all real inputs, including zero vectors. -/

@[expose] public section
namespace GraphClustering.UniformProbe

open UniformVec
open scoped RealInnerProductSpace
open Probe (E Op Rect Hist)
variable {n p : ℕ} {s : State n p} {z : Hist n p}

theorem k_ok (K : Op n) (X : Rect n p) (s : State n p) (a : Row n) :
    Mat (read (entries K) (entries X) s a) (kMat n p) 1 K :=
  fun i j => S.var (ι := Slot n p) _ (.K i j)

theorem m_ok (K : Op n) (X : Rect n p) (s : State n p) (a : Row n) :
    Mat (read (entries K) (entries X) s a) (mMat n p) 1 X :=
  fun i j => S.var (ι := Slot n p) _ (.M i j)

theorem temp_ok (K : Op n) (X : Rect n p) (s : State n p) (a : E n) :
    Vec (read (entries K) (entries X) s (row a)) (temp n p) 1 a :=
  fun j => S.var (ι := Slot n p) _ (.temp j)

theorem project_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (i : Fin n) :
    Vec (read (entries K) (entries X) s 0) (project p i) (productCost n p)
      (Probe.act i.val z (X (Probe.Q z i.val))) := by
  have hq : Vec (read (entries K) (entries X) s 0) (qi p i) 1 (Probe.Q z i.val) :=
    fun j => (S.var (read (entries K) (entries X) s 0) (.Q i.castSucc j)).congr (congrFun (hs.2 i.castSucc) j)
  exact (left_ok K X hs 0 i).apply (Vec.smul (scale_ok _ n) ((m_ok K X s 0).apply hq))

theorem turn_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (i : Fin n) (a : E n) :
    Vec (read (entries K) (entries X) s (row a)) (turn p i) (turnCost n)
      (Probe.turn i.val z a K) := by
  have hl := left_ok K X hs (row a) i
  exact (hl.apply ((k_ok K X s (row a)).apply (temp_ok K X s a))).normal hl

theorem advance_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (i : Fin n) (w : E n) :
    Vec (read (entries K) (entries X) s (row w)) (advance p i) (advanceCost n p)
      (Probe.advance i.val z (Probe.respond i.val z (ContinuousLinearMap.adjoint X w))) := by
  have hr := right_ok K X hs (row w) i
  have hb := (m_ok K X s (row w)).adj.apply (temp_ok K X s w)
  exact (hr.apply (Vec.smul (scale_ok _ p) hb)).normal hr

theorem score_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (i : Fin n) (a : E n) :
    S (read (entries K) (entries X) s (row a)) (score p i) (scoreCost n p)
      (Probe.ratio n p * (⟪a,K a⟫ - Probe.tr (Probe.compK K i.val z) / n)) := by
  have hl := left_ok K X hs (row a) i
  have hk := k_ok K X s (row a)
  have ha := temp_ok K X s a
  have hd := ha.inner (hk.apply ha)
  have htr := (hl.mul (hk.mul hl)).trace
  exact (ratio_ok _ n p).mul (hd.sub (htr.div (constNat_ok _ n)))

noncomputable def shift (K : Op n) (X : Rect n p) (i : ℕ) (z : Hist n p) :=
  Probe.row X i (Probe.column K X i z 0) 0

theorem shift_W (K : Op n) (X : Rect n p) (i : ℕ) (z : Hist n p) :
    Probe.W (shift K X i z) =
      Function.update (Probe.W z) i (Probe.turn i z (Probe.act i z (X (Probe.Q z i))) K) := by
  simp only [shift,Probe.row,Probe.column,Probe.W,zero_add]

theorem shift_Q (K : Op n) (X : Rect n p) (i : ℕ) (z : Hist n p) :
    let w := Probe.turn i z (Probe.act i z (X (Probe.Q z i))) K
    Probe.Q (shift K X i z) =
      Function.update (Probe.Q z) (i+1)
        (Probe.advance i z (Probe.respond i z (ContinuousLinearMap.adjoint X w))) := by
  simp only [shift,Probe.row,Probe.column,Probe.W,Probe.Q,Function.update_self,zero_add]
  rfl

theorem shift_A (K : Op n) (X : Rect n p) (i : ℕ) (z : Hist n p) :
    Probe.A (shift K X i z) i = Probe.act i z (X (Probe.Q z i)) := by
  simp only [shift,Probe.row,Probe.column,Probe.A,zero_add,Function.update_self]

theorem round_ok (K : Op n) (X : Rect n p) (hs : Agrees s z) (i : Fin n) :
    let r := round p i
    let out := r.next (entries K) (entries X) s i
    let z' := shift K X i.val z
    r.safe (entries K) (entries X) s ∧ Agrees out z' ∧
      out.scores = Function.update s.scores i (Probe.score K i.val z z') := by
  intro r out z'
  let a := Probe.act i.val z (X (Probe.Q z i.val))
  let w := Probe.turn i.val z a K
  let q := Probe.advance i.val z (Probe.respond i.val z (ContinuousLinearMap.adjoint X w))
  have ha := project_ok K X hs i
  have hw := turn_ok K X hs i a
  have hq := advance_ok K X hs i w
  have hv := score_ok K X hs i a
  have ea : r.projected (entries K) (entries X) s = row a :=
    funext fun j => (ha j).value
  have ew : r.direction (entries K) (entries X) s = row w := by
    rw [Round.direction,ea]
    exact funext fun j => (hw j).value
  have eq : evalRow (read (entries K) (entries X) s (row w)) r.advance = row q :=
    funext fun j => (hq j).value
  have ev : r.score.eval (read (entries K) (entries X) s (row a)) =
      Probe.score K i.val z z' := by
    rw [Probe.score,show Probe.A z' i.val = a from shift_A _ _ _ _]
    exact hv.value
  constructor
  · rw [Round.safe,ea,ew]
    exact ⟨fun j => (ha j).safe,fun j => (hw j).safe,fun j => (hq j).safe,hv.safe⟩
  have ho : out = ⟨Function.update s.W i (row w),Function.update s.Q i.succ (row q),
      Function.update s.scores i (Probe.score K i.val z z')⟩ := by
    dsimp only [out,Round.next]
    have ew' := ew
    rw [Round.direction,ea] at ew'
    rw [ea,ew',eq,ev]
  rw [ho]
  refine ⟨⟨?_,?_⟩,rfl⟩
  · intro j
    rw [show Probe.W z' = Function.update (Probe.W z) i.val w from shift_W _ _ _ _]
    exact update_eq hs.1 i w j
  · intro j
    rw [show Probe.Q z' = Function.update (Probe.Q z) (i.val+1) q from shift_Q _ _ _ _]
    exact update_eq hs.2 i.succ q j

end GraphClustering.UniformProbe
