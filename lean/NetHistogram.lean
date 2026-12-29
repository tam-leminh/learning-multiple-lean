module

public import NetFit

/-! Arithmetic certificates from adjacency entries to degrees and from degrees to the histogram. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.NetFit GraphClustering.NetEval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ n : ℕ}

def graphInput (x : Graph n) (e : Edge n) : ℝ := if x e then 1 else 0
def degreeInput (x : Graph n) (i : Fin n) : ℝ := degree x i

theorem degree_runs (i : Fin n) :
    Runs graphInput (fun x => degreeInput x i) (n*n*2+1) := by
  have h := Runs.sum (ρ := graphInput) (A := 1) (univ : Finset (Edge n))
    (fun x e => if e.1 = i ∨ e.2 = i then graphInput x e else 0)
    (fun e _ => by
      by_cases he : e.1 = i ∨ e.2 = i
      · simpa only [ite_eq_left he] using Runs.checked (Checked.var graphInput e)
      simpa only [ite_eq_right he] using Runs.checked (Checked.zero graphInput))
  refine (h.mono (by simp [Edge])).congr (fun x => ?_)
  unfold degreeInput degree
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : e.1 = i ∨ e.2 = i <;> simp [he,graphInput]

def freqWork (ℓ n : ℕ) := n*(8*ℓ+14)+1 + (1+(2*n+1)+1)+1

theorem freq_runs (hn : 0 < n) (k : Fin (2*ℓ)) :
    Runs degreeInput (fun x : Graph n => histogram ℓ x k) (freqWork ℓ n) := by
  have t (i : Fin n) : Test degreeInput (fun x : Graph n => degree x i = k.val) (8*ℓ+13) := by
    have ha := Runs.checked (Checked.var (degreeInput (n := n)) i)
    have hb := Runs.checked (Checked.nat (degreeInput (n := n)) k.val)
    refine (((Test.le ha hb).and (Test.le hb ha)).mono (by omega)).congr ?_
    intro x
    simp [degreeInput,le_antisymm_iff]
  have h := Runs.sum (ρ := degreeInput) (A := 8*ℓ+13) (univ : Finset (Fin n))
    (fun x i => if degree x i = k.val then 1 else 0) (fun i _ => Runs.congr (t i) (fun x => by split_ifs <;> rfl))
  have hv := Runs.checked ((Checked.one (degreeInput (n := n))).div
    (Checked.nat _ n) (fun _ _ => by positivity))
  refine ((h.mul hv).mono (by simp [freqWork])).congr ?_
  intro x
  simp [histogram,freq,div_eq_mul_inv]

end GraphClustering.CandidateNet
end
