module

public import UniformSlot

/-! Uniform version of the score computation lemma (Lean 31, paper 25).
Programs are generated from the three natural sizes. The work includes
initializing the shared scale and all calls of the table programs. -/

@[expose] public section
namespace GraphClustering.Uniform.Score
open GraphClustering.Cycle

variable {n p M : ℕ}

def operations (code : List (Code n p)) :=
  n+p+3 + (code.map (Expr.charge work)).sum

noncomputable def execute (X : ScoreInput n p) (code : List (Code n p)) :=
  let root := Real.sqrt ((n:ℝ)*p)
  code.map (Expr.execute (run X root))

def Safe (X : ScoreInput n p) (code : List (Code n p)) :=
  0 ≤ (n:ℝ)*p ∧
  (∀ r : ℕ, ∀ z : Fin (r+1), ∀ row ∈ Interpolation.generate z, ∀ x j, Expr.safe x (row j)) ∧
  ∀ a ∈ code,
    Expr.safe (run X (Real.sqrt ((n:ℝ)*p))) a ∧ Uses (safe X) a

private theorem sum_bound (b : ℕ) (code : List (Code n p))
    (h : ∀ a ∈ code, Expr.charge work a ≤ b) :
    (code.map (Expr.charge work)).sum ≤ code.length * b := by
  induction code with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul]
    rw [add_comm (l.length*b)]
    exact Nat.add_le_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

theorem generated_work (n p M : ℕ) :
    operations (generate n p M) ≤ (2*(n+p+M)+10)^139 := by
  let B := 2*(n+p+M)+10
  have hB : 10 ≤ B := by unfold B; omega
  have hd : 2*(n+p) ≤ B := by unfold B; omega
  have hm : M ≤ B := by unfold B; omega
  let X : ScoreInput n p := ⟨0,0,by simp [Matrix.IsSymm]⟩
  have hu (a : Code n p) (ha : a ∈ generate n p M) :
      Expr.charge work a ≤ B^137 := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have hc := order_cert X hB hd (i.val+1) (by omega) (by unfold B; omega)
    rw [show 137 = 76+61 by decide,pow_add]
    exact (Expr.charge_le (Nat.one_le_pow _ _ (by omega)) (work_le hB hd)
      hc.uses).trans (Nat.mul_le_mul_left _ hc.work)
  have he := sum_bound _ _ hu
  rw [generate,List.length_ofFn] at he
  have hl : M*B^137 ≤ B^138 := by
    rw [pow_succ' B 137]
    exact Nat.mul_le_mul_right _ hm
  have ht : B ≤ B^138 := Nat.le_self_pow (by decide) B
  have hv : B^138+B^138+1 ≤ B^139 := GraphClustering.Cycle.Compute.add_cost hB 138
  change n+p+3 + ((generate n p M).map (Expr.charge work)).sum ≤ B^139
  rw [generate]
  omega

theorem lemma31 (n p M : ℕ) :
    operations (generate n p M) ≤ (2*(n+p+M)+10)^139 ∧
    ∀ X : ScoreInput n p, Safe X (generate n p M) ∧
      execute X (generate n p M) =
        List.ofFn (fun i : Fin M => cycle (i.val+1) X.H X.Y) := by
  refine ⟨generated_work n p M,?_⟩
  intro X
  have hc (i : Fin M) := order_cert X (B := 2*(n+p+M)+10) (by omega) (by omega)
    (i.val+1) (by omega) (by omega)
  constructor
  · refine ⟨by positivity,fun _ z => Interpolation.generate_safe z,?_⟩
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    rw [run_eq]
    exact ⟨(hc i).safe,(hc i).uses.imp (fun j _ => run_safe X j)⟩
  · simp only [execute,run_eq,generate,List.map_ofFn]
    exact congrArg List.ofFn (funext fun i => (Expr.execute_eq _ _).trans (hc i).correct)

end GraphClustering.Uniform.Score
