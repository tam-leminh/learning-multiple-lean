module

public import ProbeExposure

/-! The whole history up to either end of a query pair is observable from its final state. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


def keep (i : ℕ) (x : ℕ → E n) := fun j => if j < i then x j else 0
def past (i : ℕ) (s : Hist n p) : Hist n p :=
  (keep i (W s),keep (i+1) (Q s),keep i (A s),keep i (B s))

theorem mkeep (i : ℕ) : Measurable (keep (n := n) i) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j < i
  · simpa only [keep,ite_eq_left h] using (measurable_pi_apply j :
      Measurable (fun x : ℕ → E n => x j))
  · simp only [keep,ite_eq_right h]
    exact measurable_const

theorem mpast (i : ℕ) : Measurable (past (n := n) (p := p) i) :=
  ((mkeep i).comp measurable_fst).prodMk (((mkeep _).comp measurable_snd.fst).prodMk
    (((mkeep i).comp measurable_snd.snd.fst).prodMk ((mkeep i).comp measurable_snd.snd.snd)))

theorem keep_old {j i : ℕ} (h : j ≤ i) (x : ℕ → E n) (a : E n) :
    keep j (Function.update x i a) = keep j x := by
  funext k
  unfold keep
  split
  · rw [Function.update_of_ne (by omega : k ≠ i)]
  · rfl

theorem keep_extend (x : ℕ → E n) (a : E n) (h : keep i x = x) :
    keep (i+1) (Function.update x i a) = Function.update x i a := by
  funext k
  by_cases hk : k < i+1
  · simp [keep,hk]
  · simpa only [keep,ite_eq_right hk,Function.update_of_ne (by omega : k ≠ i),
      ite_eq_right (by omega : ¬ k < i)] using congrFun h k

theorem past_run (K : Op n) (M : Rect n p) (e : E p) (i : ℕ) :
    past i (run K M e i) = run K M e i := by
  induction i with
  | zero =>
    have hz (m : ℕ) : keep 0 (0 : ℕ → E m) = 0 := by ext; simp [keep]
    exact Prod.ext (hz n) (Prod.ext (keep_extend 0 e (hz p)) (Prod.ext (hz n) (hz p)))
  | succ i ih =>
    change (keep i _,keep (i+1) _,keep i _,keep i _) = _ at ih
    have hW := congrArg Prod.fst ih
    have hQ := congrArg (fun z : Hist n p => z.2.1) ih
    have hA := congrArg (fun z : Hist n p => z.2.2.1) ih
    have hB := congrArg (fun z : Hist n p => z.2.2.2) ih
    exact Prod.ext (keep_extend _ _ hW) (Prod.ext (keep_extend _ _ hQ)
      (Prod.ext (keep_extend _ _ hA) (keep_extend _ _ hB)))

theorem past_draw (K : Op n) (X : Rect n p) (s : Hist n p) (x : E n) (y : E p)
    {j : ℕ} (hj : j ≤ i) : past j (draw K X i s x y) = past j s := by
  simp only [past,draw,row,column,W,Q,A,B,keep_old hj,keep_old (Nat.succ_le_succ hj)]

theorem past_prefix (K : Op n) (M : Rect n p) (e : E p) {j : ℕ} (hj : j ≤ i) :
    past j (run K M e i) = run K M e j := by
  induction i, hj using Nat.le_induction with
  | base => exact past_run _ _ _ _
  | succ i h ih =>
    exact (past_draw K M (run K M e i) 0 0 h).trans ih

end GraphClustering.Probe
end
