module

public import CycleDiagEncodeBase

/-! An ordered decomposition of an integer interval at an arbitrary set
of cuts. Both ends are cuts, and consecutive cuts are strictly separated. -/

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Cut

private theorem sum_before {n : ℕ} (l : Fin n → ℕ) (i : Fin n) :
    (∑ j ∈ Iio i, l j) = ∑ j, if j < i then l j else 0 := by
  rw [← sum_filter, show univ.filter (fun j => j < i) = Iio i by ext; simp]

private theorem before_head {n : ℕ} (l : Fin (n+1) → ℕ) :
    (∑ j ∈ Iio (0 : Fin (n+1)), l j) = 0 := by
  rw [sum_before]
  simp

private theorem before_tail {n : ℕ} (b : ℕ) (l : Fin n → ℕ) (i : Fin n) :
    (∑ j ∈ Iio i.succ, Fin.cons (α := fun _ => ℕ) b l j) = b + ∑ j ∈ Iio i, l j := by
  rw [sum_before, sum_before, Fin.sum_univ_succ]
  simp

theorem exists_lengths {n : ℕ} (A : ℕ → Prop) (h0 : A 0) (hn : A n) :
    ∃ (d : ℕ) (l : Fin d → ℕ), (∑ j, l j) = n ∧
    (∀ j, let s := ∑ i ∈ Iio j, l i
          0 < l j ∧ A s ∧ A (s+l j) ∧ ∀ r, 0 < r → r < l j → ¬ A (s+r)) ∧
    (∀ i < n, ∃ j t, t < l j ∧ (∑ h ∈ Iio j, l h) + t = i) := by
  classical
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    by_cases hn' : 0 < n
    swap
    · have : n = 0 := by omega
      subst n
      exact ⟨0, fun _ => 0, by simp, fun j => Fin.elim0 j, by simp⟩
    have hex : ∃ b, 0 < b ∧ A b := ⟨n,hn',hn⟩
    let b := Nat.find hex
    have hbn : b ≤ n := Nat.find_min' hex ⟨hn',hn⟩
    obtain ⟨hb,hA⟩ := (show 0 < b ∧ A b from Nat.find_spec hex)
    obtain ⟨d,l,ht,hl,hc⟩ := ih (n-b) (by omega) (fun t => A (b+t))
      (by simpa using hA) (by simpa [Nat.add_sub_of_le hbn])
    refine ⟨d+1, Fin.cons b l, ?_, ?_, ?_⟩
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, ht]
      omega
    · intro j
      cases j using Fin.cases with
      | zero =>
        dsimp only
        rw [before_head, Fin.cons_zero, zero_add]
        exact ⟨hb,h0,hA, fun r hr hr' h => Nat.find_min hex hr'
          ⟨hr,by simpa using h⟩⟩
      | succ j =>
        dsimp only
        rw [before_tail, Fin.cons_succ]
        simpa only [Nat.add_assoc] using hl j
    · intro i hi
      by_cases hib : i < b
      · exact ⟨0,i,by simpa using hib,by rw [before_head, zero_add]⟩
      obtain ⟨j,t,ht,hj⟩ := hc (i-b) (by omega)
      refine ⟨j.succ,t,by simpa using ht,?_⟩
      rw [before_tail]
      omega

end GraphClustering.Cycle.Diag.Cut
end
