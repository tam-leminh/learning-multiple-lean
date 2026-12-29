module

public import NetFitPoint

/-! Work for the minimizer. Each ordered pair of codes is compared.
The predetermined lexicographic order uses a weak comparison in one
direction and a strict one in the other, including exact ties. The
bound charges all comparisons again for each output coordinate. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetFit

open Degree NetEval

variable {ℓ d n : ℕ} {δ R : ℝ}

def count (ℓ d n : ℕ) := (d * (d*n)) ^ (2*ℓ - 1)

def winnerWork (ℓ d n : ℕ) :=
  boxWork ℓ d n + (count ℓ d n * (boxWork ℓ d n + (2*scoreWork ℓ d n + 5) + 6) + 1) + 1

def coordWork (ℓ d n : ℕ) :=
  count ℓ d n * (winnerWork ℓ d n + pointWork ℓ d n + 2) + 1

def fitWork (ℓ d n : ℕ) := 2 * ℓ * coordWork ℓ d n

variable [NeZero ℓ]

theorem key_test (hd : 0 < d) (hn : 0 < n) (i j : Index ℓ d n) :
    Test read (fun x => key x i ≤ key x j) (2*scoreWork ℓ d n+5) := by
  have hi := Runs.checked (score_checked hd hn i)
  have hj := Runs.checked (score_checked hd hn j)
  by_cases hij : tie i ≤ tie j
  · refine ((Test.le hi hj).mono (by omega : _ ≤ 2*scoreWork ℓ d n + 5)).congr ?_
    intro x
    change _ ↔ toLex (score x i, tie i) ≤ toLex (score x j, tie j)
    rw [Prod.Lex.le_iff]
    simp only [ofLex_toLex, hij, and_true]
    exact le_iff_lt_or_eq
  · refine ((Test.le hj hi).not.mono (by omega : _ ≤ 2*scoreWork ℓ d n + 5)).congr ?_
    intro x
    change _ ↔ toLex (score x i, tie i) ≤ toLex (score x j, tie j)
    rw [Prod.Lex.le_iff]
    simp only [ofLex_toLex, hij, and_false, or_false, not_le]

theorem flag_runs (hd : 0 < d) (hn : 0 < n) (i : Index ℓ d n) :
    Runs read (fun x => flag x i) (winnerWork ℓ d n) := by
  have h := Test.all (fun (x : Data ℓ) (j : Index ℓ d n) => eligible x j → key x i ≤ key x j)
    (fun j => (eligible_test hd hn j).imp (key_test hd hn i j))
  rw [code_card] at h
  exact (eligible_test hd hn i).and h

theorem select_runs (hd : 0 < d) (hn : 0 < n) (k : Fin ℓ) :
    Runs read (fun x => (select d n x).1 k) (coordWork ℓ d n) ∧
    Runs read (fun x => (select d n x).2 k) (coordWork ℓ d n) := by
  have hw := Runs.sum univ
    (fun (x : Data ℓ) (i : Index ℓ d n) => flag x i * (point (d*n) i).1 k)
    (fun i _ => (flag_runs hd hn i).mul (Runs.checked (point_checked hd hn i k).1))
  have hr := Runs.sum univ
    (fun (x : Data ℓ) (i : Index ℓ d n) => flag x i * (point (d*n) i).2 k)
    (fun i _ => (flag_runs hd hn i).mul (Runs.checked (point_checked hd hn i k).2))
  rw [card_univ, code_card] at hw hr
  exact ⟨hw,hr⟩

def fitInput (δ R : ℝ) (z : Fin (2*ℓ) → ℝ) : Input ℓ → ℝ := read (δ,R,z)

theorem fit_runs (δ R : ℝ) (hn : 0 < n) (k : Fin ℓ) :
    Runs (fitInput δ R) (fun z => (fit δ R n z).1 k) (coordWork ℓ (scale δ R) n) ∧
    Runs (fitInput δ R) (fun z => (fit δ R n z).2 k) (coordWork ℓ (scale δ R) n) := by
  obtain ⟨⟨t,ht,tw,te,ts⟩,⟨u,hu,uw,ue,us⟩⟩ := select_runs (scale_pos δ R) hn k
  exact ⟨⟨t,ht,tw,fun z => te (δ,R,z),fun z => ts (δ,R,z)⟩,
    ⟨u,hu,uw,fun z => ue (δ,R,z),fun z => us (δ,R,z)⟩⟩

theorem fit_measurable (δ R : ℝ) (hn : 0 < n) :
    Measurable (fit (ℓ := ℓ) δ R n) := by
  have hm (a : Input ℓ) : Measurable fun z => fitInput δ R z a := by
    cases a with
    | freq i => exact measurable_pi_apply i
    | _ => exact measurable_const
  exact Measurable.prodMk (Measurable.of_eval fun k => (fit_runs δ R hn k).1.measurable hm)
    (Measurable.of_eval fun k => (fit_runs δ R hn k).2.measurable hm)

end GraphClustering.NetFit
end
