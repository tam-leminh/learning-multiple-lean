module

public import UniformPathDPCorrect

/-! Each table fill charges for its expression trees and one write per
address. All endpoint pairs, repetitions and lengths contribute to the
cost, including arithmetic construction of the normalization constants. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformPathDP

open NetEval GraphClustering.Path GraphClustering.Path.Color
open GraphClustering.Uniform (Ordered)
open UniformDyadic (natExpr_ops fac_ops power_ops sumExpr_ops)

variable {n j L R K P a b : ℕ} {I A : Type}

theorem Fill.bound (p : Fill I A) (h : ∀ i, (p.code i).ops + 1 ≤ b) :
    p.work ≤ p.addresses.length * b := by
  obtain ⟨xs,code⟩ := p
  change ∀ i, (code i).ops + 1 ≤ b at h
  change (xs.map (fun i => (code i).ops + 1)).sum ≤ xs.length * b
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,add_comm _ b]
    exact Nat.add_le_add (h i) ih

theorem init_cost (s : State n j) : (initial s).ops + 1 ≤ (j+1)*4 + 2 := by
  apply Nat.add_le_add_right
  apply sumExpr_ops (a := 3)
  intro i
  split_ifs <;> exact le_rfl

theorem move_cost (s : State n j) : (moveCode s).ops + 1 ≤ n*4 + 2 := by
  apply Nat.add_le_add_right
  exact sumExpr_ops (a := 3) (fun _ => le_rfl)

theorem update_cost (s : State n j) : (updateCode s).ops + 1 ≤ (j+1)*4 + 2 := by
  apply Nat.add_le_add_right
  apply sumExpr_ops (a := 3)
  intro i
  split <;> exact le_rfl

theorem finish_cost (j : ℕ) (s : Pair n) :
    (finishCode j s).ops + 1 ≤ 14 * (j+1)^2 := by
  simp only [finishCode,rhoCode,Expr.ops,fac_ops,power_ops,natExpr_ops]
  nlinarith

theorem pair_length (n : ℕ) : (Ordered.items (Pair n)).length = n^2 := by
  simp [Pair,pow_two]

theorem draw_cost (n j b : ℕ) : (draw n j).work ≤ 12 * estimateCost n j b := by
  let N := 2^(j+1)*n^2
  let u := (j+1)*(b+2)
  let q := u + j * (n*2 + u)
  have hi : (draw n j).init.work ≤ N * ((j+1)*4 + 2) := by
    rw [show N = (draw n j).init.addresses.length from (states_length n j).symm]
    exact Fill.bound _ init_cost
  have hm : (draw n j).move.work ≤ N * (n*4 + 2) := by
    rw [show N = (draw n j).move.addresses.length from (states_length n j).symm]
    exact Fill.bound _ move_cost
  have hu : (draw n j).update.work ≤ N * ((j+1)*4 + 2) := by
    rw [show N = (draw n j).update.addresses.length from (states_length n j).symm]
    exact Fill.bound _ update_cost
  have hf : (draw n j).finish.work ≤ n^2 * (14 * (j+1)^2) := by
    rw [show n^2 = (draw n j).finish.addresses.length from (pair_length n).symm]
    exact Fill.bound _ (finish_cost j)
  have hr : (j+1)*4 + 2 + j*(n*4 + 2 + ((j+1)*4 + 2)) ≤ 4*q := by
    unfold q u
    nlinarith [Nat.zero_le (j^2*b),Nat.zero_le (j*b)]
  have hs : 14*(j+1)^2 ≤ 7*q := by
    unfold q u
    nlinarith [Nat.zero_le (j^2*b),Nat.zero_le (j*b)]
  have hn : n^2 ≤ N := Nat.le_mul_of_pos_left _ (by positivity)
  rw [Draw.work]
  calc
    _ ≤ N * ((j+1)*4 + 2) + j*(N*(n*4+2)+N*((j+1)*4+2)) + n^2 * (14*(j+1)^2) :=
      Nat.add_le_add (Nat.add_le_add hi (Nat.mul_le_mul_left _ (Nat.add_le_add hm hu))) hf
    _ = N * ((j+1)*4 + 2 + j*(n*4 + 2 + ((j+1)*4 + 2))) + n^2 * (14*(j+1)^2) := by ring
    _ ≤ N*(4*q) + N*(7*q) := Nat.add_le_add (Nat.mul_le_mul_left _ hr) (Nat.mul_le_mul hn hs)
    _ ≤ 12*(N*q + n^2) := by nlinarith only [Nat.zero_le (N*q),Nat.zero_le (n^2)]
    _ = _ := rfl

theorem mean_cost (R : ℕ) (k : Fin L) (s : Pair n) : (meanCode R k s).ops ≤ 4*R+3 := by
  rw [meanCode]
  split
  · rw [Expr.ops]; omega
  · rw [Expr.ops,natExpr_ops]
    refine (Nat.add_le_add_right (Nat.add_le_add_right
        (sumExpr_ops (a := 1) (fun _ => le_rfl)) _) _).trans ?_
    omega

theorem combine_cost (L R : ℕ) (s : Pair n) :
    (combineCode L R s).ops + 1 ≤ L*(2*L+4*R+6)+2 := by
  apply Nat.add_le_add_right
  apply sumExpr_ops (a := 2*L+4*R+5)
  intro k
  rw [Expr.ops,power_ops,Expr.ops]
  have := mean_cost R k s
  omega

theorem stages_cost (n L R b : ℕ) :
    R * (∑ k, ((generate n L R).stage k).work) ≤ 12 * drawCost n L R b := by
  have h (k : Fin L) : ((generate n L R).stage k).work ≤ 12 * estimateCost n L b :=
    (draw_cost _ _ b).trans (Nat.mul_le_mul_left _ (estimateCost_mono k.isLt))
  refine (Nat.mul_le_mul_left R (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))).trans_eq ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,drawCost]
  ring

theorem work_le (n L R b : ℕ) :
    (generate n L R).work ≤ 12 * approxCost n L R b + 2*n^2 := by
  have hf : (generate n L R).combine.work ≤ n^2 * (L*(2*L+4*R+6)+2) := by
    rw [show n^2 = (generate n L R).combine.addresses.length from (pair_length n).symm]
    exact Fill.bound _ (combine_cost L R)
  have h : L*(2*L+4*R+6) ≤ 12*(L*(L+(R+1)+2)) := by nlinarith
  rw [Program.work]
  refine (Nat.add_le_add (stages_cost n L R b) (hf.trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_right h _)))).trans_eq ?_
  unfold approxCost
  ring

theorem work_poly_all (hp : BitProgram n L K P) :
    (generate n L (n^K)).work ≤ 1000*n^P + 2*n^2 := by
  have h := (Nat.le_add_left _ _).trans hp.cost
  exact (work_le n L _ _).trans (Nat.add_le_add_right
    ((Nat.mul_le_mul_left 12 h).trans (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))) _)

theorem work_poly (hp : BitProgram n L K P) (hL : 0 < L) :
    (generate n L (n^K)).work ≤ 1000*n^P := by
  have h := (Nat.le_add_left _ _).trans hp.cost
  have he : n^2 ≤ approxCost n L (n^K) (trialCost L n) :=
    (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_left _ _)
  exact (work_le n L _ (trialCost L n)).trans (by omega)

/-- The bound only uses the palette cap. No prior circuit is required. -/
theorem polynomial (K : ℕ) (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) :
    (generate n L (n^K)).work ≤ 338*n^(K+a+8) := by
  have ht := approxCost_le K hL ha (Nat.zero_le _)
  have he : n^2 ≤ n^(K+a+8) := Nat.pow_le_pow_right (by omega) (by omega)
  exact (work_le n L _ 0).trans (by omega)

/-- At the statistical cutoff the table cap is polynomial in n. -/
theorem eventually_poly {B : ℝ} (hB : 0 < B) (hB' : B < 1) (K : ℕ) :
    ∃ P : ℕ, ∀ᶠ n : ℕ in Filter.atTop, ∀ L : ℕ, previousFails B n L →
      (generate n L (n^K)).work ≤ 338*n^P := by
  obtain ⟨a,ha⟩ := table_length_power hB hB'
  refine ⟨K+a+8,?_⟩
  filter_upwards [ha] with n hn
  intro L hL
  exact polynomial K (hn L hL).1 (hn L hL).2

end GraphClustering.UniformPathDP
