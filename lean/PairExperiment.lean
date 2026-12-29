module

public import PairTestVariance
public import PathMatrixGraph
public import PairVertex
public import PairDirection

/-! Appendix E. The decision only uses the upper triangle, the shared posterior draws,
and the feature matrix. The direction and the noise are independent Gaussian products. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
open GraphClustering.Cycle GraphClustering.Degree

namespace GraphClustering.PairTest

variable {n p ℓ : ℕ}

abbrev Side (n ℓ : ℕ) := Degree.Graph n × (Fin n → Fin ℓ)
abbrev Observation (n p ℓ : ℕ) := Side n ℓ × Entries n p

def testMatrix (η : Param ℓ) (e : Triple ℓ) (L : ℕ) (a : Side n ℓ) : Path.Mat n :=
  Path.raw (Path.fromGraph η a.1 a.2) L (Path.fromTriple η e)

theorem measurable_score (H : Path.Mat n) :
    Measurable fun y : Entries n p => cycleScore n H (noiseMatrix y) := by
  apply Continuous.measurable
  unfold cycleScore cycle wick
  apply continuous_finsetSum
  intro k _
  apply Continuous.div_const
  apply Continuous.div_const
  apply continuous_finsetSum
  intro d _
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact (Polynomial.continuous_aeval _).comp (continuous_apply i)

def pathRule (n p : ℕ) (η : Param ℓ) (e : Triple ℓ) (L : ℕ) : Rule (Observation n p ℓ) where
  normalized := {o | 0 < Path.Z (testMatrix η e L o.1)}
  measurable_normalized := measurableSet_lt measurable_const
    ((measurable_of_countable (fun a : Side n ℓ => Path.Z (testMatrix η e L a))).comp
      measurable_fst)
  score o := cycleScore n (Path.normalized (testMatrix η e L o.1)) (noiseMatrix o.2)
  measurable_score := measurable_from_prod_countable_right fun a =>
    measurable_score (p:=p) (Path.normalized (testMatrix η e L a))

def unitDirection (w : Fin p → ℝ) : Fin p → ℝ := fun j => w j / Real.sqrt p

def directionEvent (p : ℕ) (t : ℝ) : Set (Fin p → ℝ) :=
  {w | |(∑ j : Fin p, (w j)^2) / (p : ℝ) - 1| ≤ t}

theorem directionEvent_measurable (p : ℕ) (t : ℝ) : MeasurableSet (directionEvent p t) := by
  unfold directionEvent
  exact measurableSet_le (by fun_prop) measurable_const

theorem direction_inner (w : Fin p → ℝ) :
    unitDirection w ⬝ᵥ unitDirection w = (∑ j : Fin p, (w j)^2) / (p : ℝ) := by
  simp only [dotProduct, unitDirection, ← sq, div_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), Finset.sum_div]

def tolerance (n : ℕ) := (n:ℝ) ^ (-(1:ℝ) / 3)

theorem signal_error {H : Path.Mat n} {ν r K : ℝ} {X : Path.Vec n} {w : Fin p → ℝ}
    (hn : 0 < n) (hr : |r| ≤ 1)
    (hx : |ν * Path.form H X - r| ≤ K * tolerance n)
    (hw : w ∈ directionEvent p (tolerance n)) :
    |signal H ν X (unitDirection w) - r| ≤ (2 * K + 1) * tolerance n := by
  have ht : tolerance n ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num)
  let q := unitDirection w ⬝ᵥ unitDirection w
  have hq : |q - 1| ≤ tolerance n := by rw [show q = _ from direction_inner w]; exact hw
  have hq' : |q| ≤ 2 := by
    have h := abs_le.mp (hq.trans ht)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  let a := ν * Path.form H X
  change |a * q - r| ≤ _
  rw [show a * q - r = (a - r) * q + r * (q - 1) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hx hq' (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hr hq (abs_nonneg _) zero_le_one)).trans_eq (by ring)

def loadingVector (v : Vertex n ℓ) : Path.Vec n :=
  Path.signal (fun i => if (v.1.1 i).2 then 1 else -1) v.2

abbrev Info (n p ℓ : ℕ) := Vertex n ℓ × (Fin p → ℝ)

/-- Only the graph and the posterior auxiliaries are retained from the vertex
draw. The Gaussian shift is expressed in the normalized coordinates of (53). -/
def observeNetwork (ν : ℝ) (x : Info n p ℓ × Entries n p) : Observation n p ℓ :=
  (x.1.1.1.2, fun ij => x.2 ij + shift (cycleScale (Fin n) (Fin p)) ν
    (loadingVector x.1.1) (unitDirection x.1.2) ij.1 ij.2)

theorem measurable_observeNetwork (ν : ℝ) :
    Measurable (observeNetwork (n:=n) (p:=p) (ℓ:=ℓ) ν) := by
  refine Measurable.prodMk (by fun_prop) (Measurable.of_eval fun ij => ?_)
  simp only [shift, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply,
    loadingVector, Path.signal, unitDirection]
  have hs : Measurable (fun b : Bool => if b then (1:ℝ) else -1) := measurable_of_countable _
  have hb : Measurable (fun c : Info n p ℓ × Entries n p =>
      if (c.1.1.1.1 ij.1).2 then (1:ℝ) else -1) := hs.comp (by fun_prop)
  fun_prop

def experiment (p : ℕ) (μ : Measure (Vertex n ℓ)) [IsProbabilityMeasure μ]
    (ν : ℝ) (G : Set (Vertex n ℓ)) (hG : MeasurableSet G) :
    Law (Observation n p ℓ) (Info n p ℓ) (Entries n p) where
  info := μ.prod (noise (Fin p))
  noise := noise (Fin n × Fin p)
  prob_info := by unfold noise; infer_instance
  prob_noise := by unfold noise; infer_instance
  observe := observeNetwork ν
  measurable_observe := measurable_observeNetwork ν
  good := G ×ˢ directionEvent p (tolerance n)
  measurable_good := hG.prod (directionEvent_measurable p _)

theorem experiment_failure (hn : 0 < n) (hp : 0 < p)
    (μ : Measure (Vertex n ℓ)) [IsProbabilityMeasure μ]
    (ν : ℝ) (G : Set (Vertex n ℓ)) (hG : MeasurableSet G) :
    (experiment p μ ν G hG).failure ≤ μ.real Gᶜ + 2 / ((p:ℝ) * (tolerance n)^2) := by
  have : IsProbabilityMeasure (noise (Fin p)) := by unfold noise; infer_instance
  change (μ.prod (noise (Fin p))).real (G ×ˢ directionEvent p (tolerance n))ᶜ ≤ _
  have ht : 0 < tolerance n := by unfold tolerance; positivity
  have hcomp : (noise (Fin p)).real (directionEvent p (tolerance n))ᶜ ≤
      2 / ((p:ℝ) * (tolerance n)^2) := by
    simpa only [directionEvent, Set.compl_ofPred, not_le] using direction_concentration hp ht
  rw [measureReal_compl (hG.prod (directionEvent_measurable _ _)), measureReal_prod_prod,
    probReal_univ, measureReal_compl hG, probReal_univ]
  rw [measureReal_compl (directionEvent_measurable _ _), probReal_univ] at hcomp
  have ha : μ.real G ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hb : (noise (Fin p)).real (directionEvent p (tolerance n)) ≤ 1 :=
    (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
  have hmul := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  linarith only [hmul, hcomp]

def PathBounds (η : Param ℓ) (e : Triple ℓ) (L : ℕ) (ν r K : ℝ)
    (G : Set (Vertex n ℓ)) : Prop :=
  ∀ v ∈ G, 0 < Path.Z (testMatrix η e L v.1.2) ∧
    |ν * Path.form (Path.normalized (testMatrix η e L v.1.2)) (loadingVector v) - r| ≤
      K * tolerance n

def RemainderBound (p : ℕ) (η : Param ℓ) (e : Triple ℓ) (L : ℕ) (ν C : ℝ)
    (G : Set (Vertex n ℓ)) : Prop :=
  ∀ v ∈ G, ∀ w ∈ directionEvent p (tolerance n),
    let H := Path.normalized (testMatrix η e L v.1.2)
    let X := loadingVector v
    let U := unitDirection w
    scoreRemainder (testM n) (fun _ => 1) H
      (shift (cycleScale (Fin n) (Fin p)) ν X U) (signal H ν X U) ≤ C * (testTime n + 1)

theorem experiment_pairings (hn : 0 < n) (hp : 0 < p)
    (μ : Measure (Vertex n ℓ)) [IsProbabilityMeasure μ]
    {ν r K C : ℝ} {G : Set (Vertex n ℓ)} (hG : MeasurableSet G)
    {η : Param ℓ} {e : Triple ℓ} {L : ℕ}
    (hν : 0 ≤ ν) (hr : |r| ≤ 1)
    (hpath : PathBounds η e L ν r K G)
    (hrem : RemainderBound p η e L ν C G) :
    (experiment p μ ν G hG).PairingConditions (pathRule n p η e L) r (2*K+1) C := by
  refine ⟨hn, hp, rfl, ?_⟩
  rintro ⟨v, w⟩ ⟨hv, hw⟩
  obtain ⟨hz, hx⟩ := hpath v hv
  refine ⟨fun _ => hz, Path.normalized (testMatrix η e L v.1.2), ν, loadingVector v,
    unitDirection w, Path.normalized_symm (Path.raw_symm _ _ _), ?_, hν,
    signal_error hn hr hx hw, fun _ => rfl, hrem v hv w hw⟩
  simpa only [pow_two] using Path.normalized_trace hz

end GraphClustering.PairTest
end
