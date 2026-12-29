module

public import UniformPathDPProgram

/-! Every table read addresses a generated entry. The layers agree with
the subset recurrence, including the reciprocal colorful-path correction. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformPathDP

open NetEval GraphClustering.Path GraphClustering.Path.Color
open GraphClustering.Uniform (Ordered)
open UniformDyadic (natExpr_eval fac_eval power_eval sumExpr_eval
  natExpr_safe fac_safe power_safe sumExpr_safe)

variable {n j L R : ℕ} {I A B : Type}

theorem cache_eq [DecidableEq I] (fallback : B) (items : List I) (f : I → B)
    {i : I} (hi : i ∈ items) : cache fallback items f i = f i := by
  unfold cache
  induction items with
  | nil => simp at hi
  | cons a l ih =>
    rw [List.map_cons,fetch]
    by_cases h : i = a
    · rw [ite_eq_left h,h]
    rw [ite_eq_right h]
    exact ih ((List.mem_cons.mp hi).resolve_left h)

theorem Fill.run_eq [DecidableEq I] (p : Fill I A) (x : A → ℝ)
    {i : I} (hi : i ∈ p.addresses) : p.run x i = (p.code i).eval x :=
  cache_eq 0 p.addresses (fun i => (p.code i).eval x) hi

theorem initial_eval (c : Coloring n j) (a : State n j) (W : Mat n) :
    (initial a).eval (Function.uncurry (fun v => hot (c v))) = state W c 0 a := by
  rw [state_zero,initial,sumExpr_eval]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Expr.eval,Expr.eval]
  split_ifs <;> rfl

theorem move_eval (c : Coloring n j) (W : Mat n) (k : ℕ) (a : State n j) :
    (moveCode a).eval (Sum.elim (Function.uncurry W) (state W c k)) = advance W c k a := by
  rw [moveCode,sumExpr_eval]
  rfl

theorem update_eval (c : Coloring n j) (W : Mat n) (k : ℕ) (a : State n j) :
    (updateCode a).eval (Sum.elim (Function.uncurry (fun v => hot (c v)))
      (advance W c k)) = state W c (k+1) a := by
  rw [state_step,updateCode,sumExpr_eval]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Expr.eval,Expr.eval]
  split <;> rfl

theorem layer_eq (W : Mat n) (c : Coloring n j) (k : ℕ) :
    (draw n j).layer W (fun v => hot (c v)) k = state W c k := by
  induction k with
  | zero =>
    funext a
    rw [Draw.layer,Fill.run_eq _ _ (states_mem a)]
    exact initial_eval c a W
  | succ k ih =>
    have h : (draw n j).move.run (Sum.elim (Function.uncurry W) (state W c k)) =
        advance W c k := by
      funext a
      rw [Fill.run_eq _ _ (states_mem a)]
      exact move_eval c W k a
    funext a
    rw [Draw.layer,ih,h,Fill.run_eq _ _ (states_mem a)]
    exact update_eval c W k a

theorem rho_eval (x : A → ℝ) (j : ℕ) : (rhoCode j).eval x = rho j := by
  rw [rhoCode,Expr.eval,fac_eval,power_eval,natExpr_eval,Nat.cast_add,Nat.cast_one]
  rfl

theorem draw_eq (W : Mat n) (c : Coloring n j) (a : Pair n) :
    (draw n j).run W (fun v => hot (c v)) a = estimate W c a.1 a.2 := by
  rw [Draw.run,layer_eq,Fill.run_eq _ _ (Ordered.mem a)]
  change (finishCode j a).eval _ = _
  rw [finishCode,Expr.eval,Expr.eval,rho_eval]
  exact table_estimate W c a.1 a.2

theorem results_eq (W : Mat n) (C : Draws n L R) (i : Fin L × Fin R) (a : Pair n) :
    (generate n L R).results W (fun k r v => hot (C k r v)) i a =
      estimate W (C i.1 i.2) a.1 a.2 := by
  rw [Program.results,cache_eq _ _ _ (Ordered.mem i)]
  exact draw_eq W _ a

theorem mean_eval (W : Mat n) (C : Draws n L R) (t : ℝ) (k : Fin L) (a : Pair n) :
    (meanCode R k a).eval ((generate n L R).feed W (fun l r v => hot (C l r v)) t) =
      matrixMean W (C k) a.1 a.2 := by
  rw [meanCode,matrixMean,sampleMean]
  split
  next h => simp [Expr.eval,h]
  next =>
    rw [Expr.eval,sumExpr_eval,natExpr_eval]
    refine congrArg (fun y : ℝ => y / R) (Finset.sum_congr rfl ?_)
    intro r _
    rw [Expr.eval,Program.feed]
    exact results_eq W C (k,r) a

theorem run_eq (d : Data n) (C : Draws n L R) (t : ℝ) :
    (generate n L R).run (centered d) (fun k i v b => hot (C k i v) b) t =
      approximate d C t := by
  funext v w
  unfold Program.run
  rw [Matrix.of_apply,Fill.run_eq _ _ (Ordered.mem (v,w))]
  change (combineCode L R (v,w)).eval _ = _
  rw [combineCode,sumExpr_eval,approximate]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Expr.eval,power_eval,Expr.eval,mean_eval]
  rfl


theorem initial_safe (x : Marker n j → ℝ) (a : State n j) : (initial a).safe x := by
  apply sumExpr_safe
  intro b
  refine ⟨trivial,?_⟩
  split_ifs <;> trivial

theorem move_safe (x : Pair n ⊕ State n j → ℝ) (a : State n j) : (moveCode a).safe x :=
  sumExpr_safe (fun _ => ⟨trivial,trivial⟩)

theorem update_safe (x : Marker n j ⊕ State n j → ℝ) (a : State n j) : (updateCode a).safe x := by
  apply sumExpr_safe
  intro b
  refine ⟨trivial,?_⟩
  split <;> trivial

theorem rho_safe (x : A → ℝ) (j : ℕ) : (rhoCode j).safe x := by
  rw [rhoCode,Expr.safe,power_eval,natExpr_eval]
  exact ⟨fac_safe _ _,power_safe (natExpr_safe _ _) _,by positivity⟩

theorem draw_safe (W : Mat n) (h : Fin n → Fin (j+1) → ℝ) : (draw n j).Safe W h := by
  refine ⟨fun a _ => initial_safe _ a,
    fun _ _ => ⟨fun a _ => move_safe _ a,fun a _ => update_safe _ a⟩,?_⟩
  intro a _
  change (finishCode j a).safe _
  rw [finishCode,Expr.safe,rho_eval]
  exact ⟨trivial,rho_safe _ _,rho_pos _⟩

theorem mean_safe (x : MeanIndex n L R → ℝ) (k : Fin L) (a : Pair n) :
    (meanCode R k a).safe x := by
  rw [meanCode]
  split
  · trivial
  · rw [Expr.safe,natExpr_eval]
    exact ⟨sumExpr_safe (fun _ => trivial),natExpr_safe _ _,by positivity⟩

theorem combine_safe (x : MeanIndex n L R → ℝ) (a : Pair n) :
    (combineCode L R a).safe x :=
  sumExpr_safe (fun k => ⟨power_safe (t := .var none) trivial _,mean_safe x k a⟩)

theorem generate_safe (W : Mat n) (H : Indicators n L R) (t : ℝ) :
    (generate n L R).Safe W H t :=
  ⟨fun k i => draw_safe W (H k i), fun a _ => combine_safe _ a⟩

end GraphClustering.UniformPathDP
