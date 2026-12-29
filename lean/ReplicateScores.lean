module

public import ReplicateSpike

/-! Residual cycle scores, their Gaussian noise law and all shorter prefixes of a common maximum. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular GraphClustering.Cycle GraphClustering.Cycle.Multi
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {j J D M : ℕ} {A : Fin m → Op n} {a : Fin m → Spike n p}
variable {C C₀ K T b κ : ℝ}

abbrev Sample (m n p : ℕ) := Fin m → Fin n × Fin p → ℝ
abbrev raw (m n p : ℕ) := iid m (Cycle.noise (Fin n × Fin p))

instance raw_prob (m n p : ℕ) : IsProbabilityMeasure (raw m n p) := by
  unfold raw iid Cycle.noise
  infer_instance

def bundle (z : Sample m n p) : ArrayData m n p := fun i => WithLp.toLp 2 (z i)

theorem bundle_law (m n p : ℕ) : MeasurePreserving bundle (raw m n p) (standard m n p) :=
  measurePreserving_pi _ _ (f := fun _ => WithLp.toLp 2)
    (fun _ => ⟨WithLp.measurable_toLp _ _,map_pi_eq_stdGaussian⟩)

def score (A : Fin m → Op n) (j : ℕ) (Y : ArrayData m n p) :=
  ∑ i, weightedScore (4^j) (fun _ => 1) (entries (A i)) (noiseMatrix (Y i).ofLp)

theorem mscore (A : Fin m → Op n) (j : ℕ) : Measurable (score (p := p) A j) := by
  refine measurable_fun_sum _ fun i _ => ?_
  unfold weightedScore
  refine measurable_fun_sum _ fun k _ => measurable_const.mul ?_
  change Measurable (fun Y : ArrayData m n p =>
    Cycle.cycle k (entries (A i)) (noiseMatrix (Y i).ofLp))
  unfold Cycle.cycle
  refine Measurable.div_const ?_ _
  change Measurable (fun Y : ArrayData m n p =>
    wick (tracePolynomial (Fin p) (entries (A i)) k) (Y i).ofLp)
  unfold wick
  refine measurable_fun_sum _ fun d _ => measurable_const.mul ?_
  exact measurable_fun_prod _ fun e _ =>
    (Polynomial.continuous_aeval (A := ℝ) (Polynomial.hermite (d e))).measurable.comp
      ((measurable_pi_apply e).comp ((WithLp.measurable_ofLp 2 _).comp (measurable_pi_apply i)))

theorem score_zero (A : Fin m → Op n) (Y : ArrayData m n p) : score A 0 Y = 0 := by
  simp [score,weightedScore]

theorem truncate_order (hle : D ≤ M) (f : ℕ → ℝ) :
    (∑ k ∈ Icc 3 M, throughOrder D k * f k) = ∑ k ∈ Icc 3 D, f k := by
  have hf : (Icc 3 M).filter (fun k => k ≤ D) = Icc 3 D := by
    ext k
    simp only [mem_filter,mem_Icc]
    omega
  rw [← hf,sum_filter]
  exact sum_congr rfl fun k _ => by by_cases h : k ≤ D <;> simp [throughOrder,h]

theorem short_score (hle : D ≤ M) (H : Path.Mat n) (Y : Matrix (Fin n) (Fin p) ℝ) :
    weightedScore M (throughOrder D) H Y = weightedScore D (fun _ => 1) H Y := by
  unfold weightedScore
  rw [← truncate_order hle]
  exact sum_congr rfl fun k _ => by ring

theorem short_mean (hle : D ≤ M) (s : ℝ) :
    weightedMean M (throughOrder D) s = prefixMean D s := by
  unfold weightedMean prefixMean
  rw [← truncate_order hle]
  exact sum_congr rfl fun k _ => by ring

def coordinates (h : ∀ i, Sym (A i)) (a : Fin m → Spike n p) (j : ℕ) :=
  fun i => coord (h i) (a i) (throughOrder (4^j))

def center (A : Fin m → Op n) (a : Fin m → Spike n p) (j : ℕ) :=
  ∑ i, prefixMean (4^j) ((a i).rate (A i))

theorem centered_score (h : ∀ i, Sym (A i)) (ht : ∀ i, ‖(a i).t‖ = 1)
    (ha : ∀ i, 0 ≤ (a i).α) (hj : 4^j ≤ M) (z : Sample m n p) :
    signedSum M (coordinates h a j) id (fun _ => 1) z =
      score A j (bundle z + fun i => data (a i)) - center A a j := by
  simp only [signedSum,one_mul,id_eq,score,center,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [coordinates,Coordinate.centered,coord_level _ (ht i),Coordinate.value,coord_offset _ _ (ha i),
    Pi.add_apply,noise_add]
  exact congrArg₂ (· - ·) (short_score hj _ _) (short_mean hj _)

theorem time_eq (m j : ℕ) : (m:ℝ) * prefixMean (4^j) 1 = cycleTime m j := by
  simp only [prefixMean,one_pow,cycleTime]

theorem score_variance [NeZero n] (h : ∀ i, Sym (A i)) (a : Fin m → Spike n p)
    (htr : ∀ i, tr (A i ^ 2) = n) (hj : 4^j ≤ M) :
    comparisonVar M (coordinates h a j) id (fun _ => 1) = cycleTime m j := by
  have he (i : Fin m) : (entries (A i) ^ 2).trace = (n:ℝ) := by
    rw [trace_entries_pow,htr]
  simp only [comparisonVar,replicateForm,id_eq,one_mul,sum_ite_eq,mem_univ,ite_true]
  refine Eq.trans (b := ∑ _i : Fin m, prefixMean (4^j) 1)
    (sum_congr rfl fun i _ => comparison_short (he i) hj) ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,time_eq]

theorem score_center (h : ∀ i, -1 ≤ (a i).rate (A i))
    (hb : ∀ i, (4:ℝ)^j * |(a i).rate (A i) - 1| ≤ K) :
    cycleTime m j - m*(K/2) ≤ center A a j := by
  rw [← time_eq,center,← mul_sub]
  have h1 (i : Fin m) : prefixMean (4^j) 1 - K/2 ≤ prefixMean (4^j) ((a i).rate (A i)) := by
    have he := prefixMean_lower (4^j) (h i) (abs_nonneg ((a i).rate (A i) - 1))
      (by linarith only [(neg_le_abs ((a i).rate (A i)-1))])
    rw [Nat.cast_pow,Nat.cast_ofNat] at he
    linarith only [he,hb i]
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (sum_le_sum (s := univ) fun i _ => h1 i)


end GraphClustering.Replicate
end
