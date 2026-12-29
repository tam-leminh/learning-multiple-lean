module

public import FewMass

/-! Joint measurability of the empirical restrictions, including every finite set of degrees. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.PairTest GraphClustering.Interval GraphClustering.Empirical
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Few

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c η b : ℝ} {m n p : ℕ}
variable {h : Region P a u U z r K}


theorem mavg (h : Region P a u U z r K) (l : ℝ) (F : Test ℓ) (y : Label ℓ) :
    Measurable fun x => F.avg (h.pop l x) y := by
  have hi (x : Point i j g) : Integrable (F.val y) ((h.pop l x).b y.1) := by
    refine Integrable.of_bound (F.cont y).aestronglyMeasurable 8 ?_
    exact ((h.pop l x).support y.1).mono fun v hv =>
      by simpa only [Real.norm_eq_abs] using F.bound y v hv
  unfold Test.avg
  simp_rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hi _)]
  have hm := mloading h l y.1
  have hf := (F.cont y).measurable
  exact ((Measure.measurable_lintegral hf.ennreal_ofReal).comp hm).ennreal_toReal.sub
    ((Measure.measurable_lintegral hf.neg.ennreal_ofReal).comp hm).ennreal_toReal

theorem mrate (h : Region P a u U z r K) (l : ℝ) (F : Test ℓ) (k : ℕ) :
    Measurable fun x => F.rate (h.pop l x) k := by
  simp only [Test.rate,Empirical.target,h.eta]
  exact measurable_fun_sum _ fun y _ =>
    (measurable_const.mul (mavg h l F y)).mul measurable_const

theorem mclose (h : Region P a u U z r K) (l : ℝ) (F : Test ℓ) (ε : ℝ) :
    MeasurableSet {v : Point i j g × Vertex n ℓ | F.close (h.pop l v.1) ε v.2} := by
  simp_rw [Test.close_iff,Set.ofPred_forall]
  refine MeasurableSet.iInter fun S => measurableSet_le ?_ measurable_const
  have he (k : ℕ) : Measurable fun v : Point i j g × Vertex n ℓ =>
      F.error (h.pop l v.1) k v.2 := by
    unfold Test.error Test.center
    refine measurable_fun_sum _ fun i' _ => ?_
    exact ((F.meas_stat k i').comp measurable_snd).sub ((mrate h l F k).comp measurable_fst)
  simp only [Test.partialSum,← Real.norm_eq_abs]
  exact measurable_fun_sum _ fun k _ => (he k).norm.const_mul _

theorem same_checks {Q : Population ℓ} {R : ℝ} (hp : Empirical.Valid P.η P.τ R)
    (hq : Empirical.Valid Q.η Q.τ R) (he : P.η = Q.η) :
    checks hp = checks hq := by
  have hs : scaled P R = scaled Q R :=
    congrArg (fun η : Param ℓ => fun i => η.2 i/R) he
  have ha : signTest (scaled P R) (scaled_le hp) = signTest (scaled Q R) (scaled_le hq) := by
    congr 1
  unfold checks
  rw [ha]

theorem mempirical [NeZero ℓ] (h : Region P a u U z r K) {l : ℝ}
    (hr : ∀ x, Reference.Range (h.pop l x) δ T) (ε : ℝ) :
    MeasurableSet {v : Point i j g × Vertex n ℓ |
      Reference.empirical (hr v.1) ε v.2} := by
  have he (x : Point i j g) : checks (hr x).valid = checks (hr z).valid :=
    same_checks (hr x).valid (hr z).valid ((h.eta l x).trans (h.eta l z).symm)
  simp only [Reference.empirical,pass,he,Set.ofPred_and,Set.ofPred_forall]
  exact (MeasurableSet.iInter (fun i' => ((measurable_pi_apply i').comp measurable_snd.snd)
    measurableSet_Icc)).inter (MeasurableSet.iInter fun k => mclose h l (checks (hr z).valid k) _)

end GraphClustering.Few
end
