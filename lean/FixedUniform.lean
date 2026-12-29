module

public import FixedTest
public import FixedDiagonal

/-! A single measurable test for each pair of dimensions, with uniform
error bounds on every bounded range of aspect ratios. -/

@[expose] public section
noncomputable section

namespace GraphClustering.LocalLaw

open Filter Topology MeasureTheory GraphClustering.Degree GraphClustering.PairTest

/-- If every sequence with bounded aspect ratio eventually satisfies a
property, so do all dimensions in a fixed range, uniformly. -/
theorem eventually_uniform_aspect {P : ℕ → ℕ → Prop}
    (h : ∀ p : ℕ → ℕ, ∀ D : ℕ, Aspect p D → ∀ᶠ n in atTop, P n (p n)) (D : ℕ) :
    ∀ᶠ n in atTop, ∀ q : ℕ, n ≤ D * q → q ≤ D * n → P n q := by
  have choose_dim (n : ℕ) :
      ∃ k : ℕ, (n ≤ (D+1) * k ∧ k ≤ (D+1) * n) ∧
        (P n k → ∀ q : ℕ, n ≤ D * q → q ≤ D * n → P n q) := by
    by_cases hh : ∀ q : ℕ, n ≤ D * q → q ≤ D * n → P n q
    · have hn : n ≤ (D+1) * n := by rw [Nat.succ_mul]; omega
      exact ⟨n, ⟨hn, hn⟩, fun _ => hh⟩
    · push Not at hh
      obtain ⟨q, hlo, hhi, hbad⟩ := hh
      exact ⟨q, ⟨hlo.trans (Nat.mul_le_mul_right q (Nat.le_succ D)),
        hhi.trans (Nat.mul_le_mul_right n (Nat.le_succ D))⟩, fun hp => (hbad hp).elim⟩
  choose p hp using choose_dim
  exact (h p (D+1) (Eventually.of_forall fun n => (hp n).1)).mono
    fun n hn => (hp n).2 hn

/-- Select near-minimizers of the larger of the two errors. The choice at
each pair of dimensions is independent of the aspect bound and tolerance. -/
theorem uniform_test
    (μ ν : ∀ n q, Measure (Graph n × Entries n q))
    (h : ∀ p : ℕ → ℕ, ∀ D : ℕ, Aspect p D →
      ∃ E : ∀ n, Set (Graph n × Entries n (p n)),
        (∀ n, MeasurableSet (E n)) ∧
        Tendsto (fun n => (μ n (p n)).real (E n)ᶜ) atTop (𝓝 0) ∧
        Tendsto (fun n => (ν n (p n)).real (E n)) atTop (𝓝 0)) :
    ∃ E : ∀ n q, Set (Graph n × Entries n q),
      (∀ n q, MeasurableSet (E n q)) ∧
      ∀ D : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ q : ℕ,
        n ≤ D * q → q ≤ D * n →
        (μ n q).real (E n q)ᶜ ≤ ε ∧ (ν n q).real (E n q) ≤ ε := by
  let A := fun n q => {E : Set (Graph n × Entries n q) // MeasurableSet E}
  let _ : ∀ n q, Nonempty (A n q) := fun _ _ => ⟨∅, MeasurableSet.empty⟩
  let risk := fun n q (E : A n q) => max ((μ n q).real E.valᶜ) ((ν n q).real E.val)
  have hbd (n q : ℕ) : BddBelow (Set.range (risk n q)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨E, rfl⟩
    exact measureReal_nonneg.trans (le_max_left _ _)
  have near (n q : ℕ) : ∃ E : A n q,
      risk n q E < (⨅ F, risk n q F) + 1 / ((n : ℝ) + 1) :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ (by positivity))
  choose E hE using near
  refine ⟨fun n q => (E n q).val, fun n q => (E n q).property, ?_⟩
  intro D ε hε
  refine eventually_uniform_aspect ?_ D
  intro p B hp
  obtain ⟨F, hm, hμ, hν⟩ := h p B hp
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hμ.eventually (ge_mem_nhds (half_pos hε)),
    hν.eventually (ge_mem_nhds (half_pos hε)), ht.eventually (ge_mem_nhds (half_pos hε))]
    with n h₁ h₂ h₃
  have hF : risk n (p n) ⟨F n, hm n⟩ ≤ ε / 2 := max_le h₁ h₂
  have hb := (ciInf_le (hbd n (p n)) ⟨F n, hm n⟩).trans hF
  exact max_le_iff.mp ((hE n (p n)).le.trans ((add_le_add hb h₃).trans_eq (add_halves ε)))

end GraphClustering.LocalLaw
end
