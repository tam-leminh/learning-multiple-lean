module

public import ReflectionEvents

/-! The exact probability identity on a finite grid, using independent symmetric increments. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Reflection


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
variable {X W : ℝ≥0 → Ω → ℝ} {T s t : ℝ≥0} {n k j : ℕ} {a b : ℝ}


def past (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (j : Set.Iic t) := X j ω

def hit (T : ℝ≥0) (b : ℝ) (n k : ℕ) : Set (Set.Iic (node T n k) → ℝ) :=
  {w | b < w ⟨node T n k,Set.mem_Iic.mpr le_rfl⟩ ∧ ∀ j, ∀ hj : j < k, w ⟨node T n j,Set.mem_Iic.mpr (node_mono T n hj.le)⟩ ≤ b}

theorem hit_meas : MeasurableSet (hit T b n k) := by
  simp only [hit,Set.ofPred_and,Set.ofPred_forall]
  exact (measurableSet_lt measurable_const (measurable_pi_apply _)).inter
    (.iInter fun _ => .iInter fun _ => measurableSet_le (measurable_pi_apply _) measurable_const)

structure Segment (X : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (T : ℝ≥0) : Prop where
  pos : 0 < T
  meas : ∀ t, AEMeasurable (X t) P
  cont : ∀ᵐ ω ∂P, ContinuousOn (X · ω) (Set.Icc 0 T)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  indep : ∀ t < T, IndepFun (past X t) (X T - X t) P
  fair : ∀ t < T, 2 * P {ω | 0 < X T ω - X t ω} = 1

theorem Segment.balance (h : Segment X P T) (hk : k ≤ n) :
    2 * P {ω | First (X · ω) T b n k ∧ X (node T n k) ω < X T ω} =
      P {ω | First (X · ω) T b n k} := by
  have he : {ω | First (X · ω) T b n k ∧ X (node T n k) ω < X T ω} =
      {ω | First (X · ω) T b n k ∧ 0 < X T ω - X (node T n k) ω} := by simp [sub_pos]
  rw [he]
  have ht := node_lt h.pos hk
  have hi := (h.indep _ ht).measure_inter_preimage_eq_mul
    (hit T b n k) (Set.Ioi 0) hit_meas measurableSet_Ioi
  change 2 * P (past X (node T n k) ⁻¹' hit T b n k ∩
    (X T - X (node T n k)) ⁻¹' Set.Ioi 0) = P (past X (node T n k) ⁻¹' hit T b n k)
  rw [hi,mul_left_comm,show 2 * P ((X T - X (node T n k)) ⁻¹' Set.Ioi 0) = 1 from
    h.fair _ ht,mul_one]

theorem Segment.grid (h : Segment X P T) (n : ℕ) (b : ℝ) :
    2 * P {ω | Higher (X · ω) T b n} = P {ω | Cross (X · ω) T b n} := by
  let H (k : ℕ) := {ω | First (X · ω) T b n k ∧ X (node T n k) ω < X T ω}
  let A (k : ℕ) := {ω | First (X · ω) T b n k}
  have hH : {ω | Higher (X · ω) T b n} = ⋃ k ∈ range (n+1), H k := by
    ext ω
    simp only [Higher,H,Set.mem_ofPred_eq,Set.mem_iUnion,mem_range,Nat.lt_succ_iff,exists_prop]
  have hA : {ω | Cross (X · ω) T b n} = ⋃ k ∈ range (n+1), A k := by
    ext ω
    simp [Cross,A]
  rw [hH,hA,measure_biUnion_finset₀,measure_biUnion_finset₀,mul_sum]
  · exact sum_congr rfl fun k hk => h.balance (Nat.le_of_lt_succ (mem_range.mp hk))
  · intro i _ j _ hij
    exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω hi hj => hij (First.unique (f := (X · ω))
      (T := T) (b := b) (n := n) hi hj))
  · exact fun _ _ => first_meas h.meas
  · intro i _ j _ hij
    exact Disjoint.aedisjoint (Set.disjoint_left.mpr fun ω hi hj => hij (First.unique (f := (X · ω))
      (T := T) (b := b) (n := n) hi.1 hj.1))
  · exact fun _ _ => (first_meas h.meas).inter (nullMeasurableSet_lt (h.meas _) (h.meas _))

theorem Segment.reflect [IsProbabilityMeasure P] (h : Segment X P T) (hb : 0 ≤ b) :
    P {ω | b < peak X T ω} = 2 * P {ω | b < X T ω} := by
  have h₁ := measure_limit (A := fun n => {ω | Cross (X · ω) T b n})
    (fun _ => cross_meas h.meas)
    (nullMeasurableSet_lt (aemeasurable_const (b := b)) (peak_meas h.pos h.cont h.meas))
    (h.cont.mono fun _ hf => detect h.pos hf)
  have h₂ := measure_limit (A := fun n => {ω | Higher (X · ω) T b n})
    (fun _ => higher_meas h.meas)
    (nullMeasurableSet_lt (aemeasurable_const (b := b)) (h.meas T))
    ((h.cont.and h.zero).mono fun _ hf => higher_limit h.pos hf.1 (hf.2.trans_le hb))
  exact tendsto_nhds_unique h₁
    ((ENNReal.Tendsto.const_mul (a := 2) h₂ (Or.inr (by simp))).congr
      (fun n => h.grid n b))

end GraphClustering.Reflection
end
