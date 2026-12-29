module

public import NetWork
public import CycleSearchHorizon

/-! Reuse one candidate program at all supplied search levels. Spacings are formed by repeated halving. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

open GraphClustering.Cycle

variable {ℓ n : ℕ} {δ R τ₀ τ B : ℝ} {g : Given} {i : Index ℓ n}
variable {c : Machine ℓ} {x : Args ℓ} {k j : ℕ}


def Args.halve (x : Args ℓ) := {x with s := x.s / 2}

def Args.atLevel (x : Args ℓ) (j : ℕ) := {x with s := x.s / 2^j}

theorem Domain.halve (h : Domain δ R x) : Domain δ R x.halve :=
  ⟨h.1,div_pos h.2.1 (by norm_num),h.2.2⟩

def Machine.sweep (c : Machine ℓ) : ℕ → Args ℓ → List (List (Packet ℓ))
  | 0, _ => []
  | k+1, x => c.run x.halve :: c.sweep k x.halve

def Machine.sweepSafe (c : Machine ℓ) : ℕ → Args ℓ → Prop
  | 0, _ => True
  | k+1, x => (0 : ℝ) < 2 ∧ c.Safe x.halve ∧ c.sweepSafe k x.halve

/-- Include the halving, loop test, counter change and output list insertion.
The fit and supplied information are shared by all calls. -/
def Machine.sweepWork (c : Machine ℓ) : ℕ → Args ℓ → ℕ
  | 0, _ => 1
  | k+1, x => c.work x.halve + c.sweepWork k x.halve + 12

theorem Machine.sweep_length (c : Machine ℓ) (k : ℕ) (x : Args ℓ) :
    (c.sweep k x).length = k := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [sweep,List.length_cons,ih]

theorem Machine.sweep_at (c : Machine ℓ) (x : Args ℓ) (h : j < k) :
    (c.sweep k x)[j]? = some (c.run (x.atLevel (j+1))) := by
  induction k generalizing j x with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => simp [Machine.sweep,Args.halve,Args.atLevel]
    | succ j =>
      have he : x.halve.atLevel (j+1) = x.atLevel (j+1+1) := by
        simp only [Args.halve,Args.atLevel,div_div,pow_succ' _ (j+1)]
      rw [sweep,List.getElem?_cons_succ,ih _ (Nat.lt_of_succ_lt_succ h),he]

theorem Implements.sweep_safe {l : List (Index ℓ n)} (h : Implements c δ R τ₀ τ B g l)
    (hx : Domain δ R x) (k : ℕ) : c.sweepSafe k x := by
  induction k generalizing x with
  | zero => trivial
  | succ k ih => exact ⟨by norm_num,h.safe hx.halve,ih hx.halve⟩

theorem Sized.sweep_bound (h : Sized c n) (x : Args ℓ) (k : ℕ) :
    c.sweepWork k x ≤ 1 + k * (coefficient ℓ * (n+1)^exponent ℓ + 12) := by
  induction k generalizing x with
  | zero => simp [Machine.sweepWork]
  | succ k ih =>
    rw [Machine.sweepWork,Nat.add_mul,Nat.one_mul]
    have := h.polynomial x.halve
    have := ih x.halve
    omega

theorem levels_le (hn : 0 < n) : searchHorizon n ≤ n := by
  have hp : 0 < (n : ℝ) := by positivity
  have hl := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  have hu := roundedTime_bounds n
  have hz := log_nonneg (show (1:ℝ) ≤ n from Nat.one_le_cast.mpr hn)
  have ht : 0 ≤ roundedTime n := (div_nonneg hz (by norm_num)).trans hu.1
  apply Nat.le_of_lt_succ
  apply (Nat.floor_lt' (by omega)).mpr
  rw [div_lt_iff₀ (by positivity),Nat.cast_succ]
  have hh := mul_le_mul_of_nonneg_left hl hp.le
  linarith [log_le_sub_one_of_pos hp,rpow_nonneg ht (1/4:ℝ)]

theorem Sized.sweep_polynomial (h : Sized c n) (x : Args ℓ) (hk : k ≤ n) :
    c.sweepWork k x ≤ (coefficient ℓ + 13) * (n+1)^(exponent ℓ + 1) := by
  have hp : Cap (coefficient ℓ) (exponent ℓ)
      (fun n => coefficient ℓ * (n+1)^exponent ℓ) := fun _ => le_rfl
  have hn : Cap 1 1 id := fun _ => by simp
  have hh := (Cap.const 1 _).add (hn.mul (hp.add (Cap.const 12 _)))
  refine (h.sweep_bound x k).trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) 1).trans
    ((hh n).trans_eq ?_))
  rw [Nat.add_comm 1 (exponent ℓ)]
  ring

/-- For any supplied number of levels up to the search horizon, form the
actual lists at the successive spacings 1/2, 1/4 and so on. -/
theorem all_scales (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (τ₀ : ℝ) (g : Given), ∃ c : Machine ℓ,
      Implements c δ R τ₀ τ B g (mesh ℓ n) ∧ ∀ (η : Param ℓ) (p : Info) (M D : ℝ) (k : ℕ), InBox δ R η → 1 ≤ D →
      k ≤ searchHorizon n →
        let x : Args ℓ := ⟨η,p,M,D,1⟩
        c.sweepSafe k x ∧ c.sweepWork k x ≤ (coefficient ℓ + 13) * (n+1)^(exponent ℓ + 1) ∧
        (c.sweep k x).length = k ∧
        ∀ j < k, ∃ xs, (c.sweep k x)[j]? = some xs ∧ (xs.map Prod.fst).Nodup ∧
          ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ xs ↔
            e ∈ candidates n η τ₀ τ B g p M D (1 / 2^(j+1)) ∧ v = covariance η e := by
  filter_upwards [eventually_gt_atTop 0,candidates_polynomial ℓ hδ R hτ hB] with n hn hc
  intro τ₀ g
  obtain ⟨c,h,_⟩ := hc τ₀ g
  refine ⟨c,h,?_⟩
  intro η p M D k hη hD hk x
  have hx : Domain δ R x := ⟨hη,zero_lt_one,hD⟩
  refine ⟨h.sweep_safe hx k,h.sized.sweep_polynomial x (hk.trans (levels_le hn)),
    c.sweep_length k x,?_⟩
  intro j hj
  have hh : Domain δ R (x.atLevel (j+1)) := ⟨hη,by change (0:ℝ) < 1 / 2^(j+1); positivity,hD⟩
  exact ⟨_,c.sweep_at x hj,(h.outputs hh).1,h.mem_iff hh⟩

end GraphClustering.CandidateNet.Work
end
