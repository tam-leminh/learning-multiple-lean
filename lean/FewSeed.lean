module

public import Lemma9
public import IntervalRandom

/-! Common randomization and the degenerate case of no observations. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {m n d j p : ℕ} {L b A c₀ l r V C ξ : ℝ} {levels ε : ℕ → ℝ}
variable {Θ Ω S ι : Type} [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace S]
variable {μ : Measure Θ} {Q : Measure Ω} {c : Θ → ℝ} {gap : Θ → Θ → ℝ} {e : ℝ}
variable {K : Θ × Ω → ℝ≥0∞}


theorem seed_total [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] (hK : Measurable K)
    (B : IntervalPartition ι e) (c : Θ → ℝ) (R : Kernel Ω S) [IsMarkovKernel R] :
    total (Q ⊗ₘ R) (B.likelihood μ c (fun u => K (u.1,u.2.1))) =
      total Q (B.likelihood μ c K) := by
  refine tsum_congr fun i => ?_
  have hm : Measurable (B.likelihood μ c K i) :=
    Measurable.lintegral_prod_left' (μ := μ.restrict (c ⁻¹' B.interval i)) hK
  change (∫⁻ o : Ω × S, (B.likelihood μ c K i o.1)^2 ∂(Q ⊗ₘ R)) = _
  have hh : Measurable fun o : Ω × S => (B.likelihood μ c K i o.1)^2 :=
    (hm.comp measurable_fst).pow_const (2 : ℕ)
  rw [Measure.lintegral_compProd hh]
  simp

/-- With no observations the unconditional and restricted distributions
coincide. This also allows an arbitrary common random seed. -/
theorem lemma9_zero [IsProbabilityMeasure μ] [IsProbabilityMeasure Q] (h : Prior μ c gap d V)
    (B : IntervalPartition ι e) (he : 0 < e) (he' : e ≤ 1) :
    total Q (B.likelihood μ c (fun _ => 1)) ≤ ENNReal.ofReal (V * e) := by
  have hd : Dominated μ Q c B (fun _ _ => 1) (B.likelihood μ c (fun _ => 1)) :=
    dominated_likelihood measurable_const (Eventually.of_forall fun _ =>
      Eventually.of_forall fun _ => le_rfl) c B
  have hh := Interval.integrated h hd (Eventually.of_forall fun _ => measurable_const)
    he he' (s := {0}) (R := fun _ => 1) (fun _ _ => zero_le_one)
    (Eventually.of_forall fun x => Eventually.of_forall fun y =>
      ⟨0,by simp,Or.inl rfl,by simp [product]⟩)
  simpa [amount,spacing,min_eq_right he'] using hh

end GraphClustering.Few
end
