module

public import PathBasisVertex
public import PathSampleGraph

/-! Independent per-vertex sampling tables for the comparison experiment. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Basis

open MeasureTheory Finset Degree PairTest
open scoped ENNReal

variable {ℓ n : ℕ} {δ R τ : ℝ} {η : Param ℓ} {ν : Fin ℓ → Measure ℝ}

def atomLaw {A : Type} [MeasurableSpace A] [Fintype A] (p : A → ℝ) : Measure A :=
  ∑ x, ENNReal.ofReal (p x) • Measure.dirac x

section
variable {A : Type} [MeasurableSpace A] [Fintype A] [MeasurableSingletonClass A]
  {p : A → ℝ}

theorem atomLaw_apply (hp : ∀ a, 0 ≤ p a) (s : Set A) [DecidablePred (· ∈ s)] :
    atomLaw p s = ENNReal.ofReal (∑ x, if x ∈ s then p x else 0) := by
  rw [atomLaw, sum_apply, ENNReal.ofReal_sum_of_nonneg (fun x _ => by
    split <;> simp [hp])]
  apply sum_congr rfl
  intro x _
  by_cases h : x ∈ s <;> simp [Measure.dirac_apply,Set.indicator,h]

theorem atomLaw_prob (hp : ∀ a, 0 ≤ p a) (ht : ∑ a, p a = 1) :
    IsProbabilityMeasure (atomLaw p) :=
  ⟨by rw [atomLaw_apply hp]; simp [ht]⟩

theorem atomLaw_single (hp : ∀ a, 0 ≤ p a) (a : A) :
    atomLaw p {a} = ENNReal.ofReal (p a) := by
  classical
  rw [atomLaw_apply hp]
  simp
end

abbrev Draw (n ℓ : ℕ) :=
  Label ℓ × EdgeTable n ℓ × (Fin (n*n+1) → Fin ℓ) × (Fin ℓ → ℝ)

def degIdx (g : Graph n) (i : Fin n) : Fin (n*n+1) :=
  ⟨Degree.degree g i, Nat.lt_succ_of_le (by
    calc
      _ ≤ ∑ _ : Edge n, (1 : ℕ) := sum_le_sum fun _ _ => by split <;> simp
      _ = _ := by simp [Edge])⟩

def posteriorLaw (η : Param ℓ) (d : Fin (n*n+1)) := atomLaw (posterior η d.val)

def drawLaw (η : Param ℓ) (τ : ℝ) (ν : Fin ℓ → Measure ℝ) (i : Fin n) : Measure (Draw n ℓ) :=
  (atomLaw (labelWeight η)).prod ((atomLaw (tableMass η τ i)).prod
    ((Measure.pi (posteriorLaw (n := n) η)).prod (Measure.pi ν)))

theorem posteriorLaw_prob [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (d : Fin (n*n+1)) :
    IsProbabilityMeasure (posteriorLaw η d) :=
  atomLaw_prob (fun i => (posterior_pos hδ hη d.val i).le) (posterior_sum hδ hη d.val)

theorem drawLaw_prob [NeZero ℓ] [∀ i, IsProbabilityMeasure (ν i)]
    (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (i : Fin n) : IsProbabilityMeasure (drawLaw η τ ν i) := by
  have := atomLaw_prob (p := labelWeight η)
    (fun _ => div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)) (label_total hη)
  have := atomLaw_prob (tableMass_nonneg hδ hη ht hn i) (tableMass_total η τ i)
  have := posteriorLaw_prob (n := n) hδ hη
  unfold drawLaw
  infer_instance

def drawGraph (a : Fin n → Draw n ℓ) := tableGraph (fun i => (a i).1) (fun i => (a i).2.1)

def drawType (a : Fin n → Draw n ℓ) (i : Fin n) := (a i).2.2.1 (degIdx (drawGraph a) i)

def sampler (a : Fin n → Draw n ℓ) : Vertex n ℓ :=
  (((fun i => (drawType a i, (a i).1.2)), drawGraph a, (fun i => (a i).1.1)),
    fun i => (a i).2.2.2 (drawType a i))


abbrev State (n ℓ : ℕ) := (Fin n → Label ℓ) × Graph n × (Fin n → Fin ℓ)

variable (x : Fin n → Label ℓ) (g : Graph n) (h : Fin n → Fin ℓ)

def fiber (i : Fin n) : Set (Draw n ℓ) :=
  {swapLabels x h i} ×ˢ
  {T | ∀ j, T (j, swapLabels x h i, swapLabels x h j) = g (i,j)} ×ˢ
  ((Function.eval (degIdx g i) : (Fin (n*n+1) → Fin ℓ) → Fin ℓ) ⁻¹' {(x i).1}) ×ˢ Set.univ

def loadingAt (a : Fin n → Draw n ℓ) (i : Fin n) := (a i).2.2.2 (x i).1

theorem loadingAt_measurable : Measurable (loadingAt x) := by
  unfold loadingAt
  fun_prop

theorem fiber_measurable (i : Fin n) : MeasurableSet (fiber x g h i) :=
  (measurableSet_singleton _).prod
    ((Set.to_countable _).measurableSet.prod
      ((Set.to_countable _).measurableSet.prod MeasurableSet.univ))

theorem fiber_iff (a : Fin n → Draw n ℓ) :
    a ∈ Set.univ.pi (fiber x g h) ↔ (sampler a).1 = (x,g,h) := by
  simp only [Set.mem_univ_pi, fiber, Set.mem_prod, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Set.mem_preimage, Function.eval, Set.mem_univ, and_true]
  constructor
  · intro ha
    have hg : drawGraph a = g := by
      funext ⟨i,j⟩
      change (a i).2.1 (j, (a i).1, (a j).1) = _
      rw [(ha i).1, (ha j).1]
      exact (ha i).2.1 j
    refine Prod.ext (funext fun i => Prod.ext ?_ ?_) (Prod.ext hg (funext fun i => ?_))
    · change drawType a i = _
      rw [drawType, hg]
      exact (ha i).2.2
    · change (a i).1.2 = (x i).2
      rw [(ha i).1]
      rfl
    · exact congrArg Prod.fst (ha i).1
  · intro ha
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj ha |>.imp_right Prod.mk.inj
    intro i
    exact ⟨rfl, fun _ => rfl, rfl⟩

def rowWeight (η : Param ℓ) (τ : ℝ) (i : Fin n) :=
  labelWeight η (swapLabels x h i) *
    ((∏ j, coin (edgeRate η τ (swapLabels x h) (i,j)) (g (i,j))) *
      posterior η (Degree.degree g i) (x i).1)

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (ν i)]

theorem drawLaw_row (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (i : Fin n) {S : Set ℝ} (hS : MeasurableSet S) :
    drawLaw η τ ν i ({a | a.2.2.2 (x i).1 ∈ S} ∩ fiber x g h i) =
    ENNReal.ofReal (rowWeight x g h η τ i) * ν (x i).1 S := by
  classical
  have := posteriorLaw_prob (n := n) hδ hη
  have := atomLaw_prob (tableMass_nonneg hδ hη ht hn i) (tableMass_total η τ i)
  have ht' : 0 ≤ ∏ j, coin (edgeRate η τ (swapLabels x h) (i,j)) (g (i,j)) := by
    rw [← tableMass_row η τ i (swapLabels x h) g]
    exact sum_nonneg fun T _ => by split; exact tableMass_nonneg hδ hη ht hn i T; exact le_rfl
  have hh (u) : 0 ≤ labelWeight η u := div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)
  have he : {a : Draw n ℓ | a.2.2.2 (x i).1 ∈ S} ∩ fiber x g h i =
      {swapLabels x h i} ×ˢ
      {T | ∀ j, T (j, swapLabels x h i, swapLabels x h j) = g (i,j)} ×ˢ
      ((Function.eval (degIdx g i) : (Fin (n*n+1) → Fin ℓ) → Fin ℓ) ⁻¹' {(x i).1}) ×ˢ
      ((Function.eval (x i).1 : (Fin ℓ → ℝ) → ℝ) ⁻¹' S) := by
    ext a
    simp [fiber, Function.eval, and_comm, and_left_comm, and_assoc]
  rw [he, drawLaw, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    atomLaw_single hh, atomLaw_apply (tableMass_nonneg hδ hη ht hn i),
    (measurePreserving_eval _ _).measure_preimage (measurableSet_singleton _).nullMeasurableSet,
    (measurePreserving_eval _ _).measure_preimage hS.nullMeasurableSet,
    posteriorLaw, atomLaw_single (fun u => (posterior_pos hδ hη _ u).le),
    rowWeight, ENNReal.ofReal_mul (hh _), ENNReal.ofReal_mul ht',
    ← tableMass_row η τ i (swapLabels x h) g]
  simp only [mul_assoc]
  rfl
theorem rowWeight_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (i : Fin n) : 0 ≤ rowWeight x g h η τ i := by
  unfold rowWeight
  refine mul_nonneg (div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num))
    (mul_nonneg ?_ (posterior_pos hδ hη _ _).le)
  rw [← tableMass_row η τ i (swapLabels x h) g]
  exact sum_nonneg fun T _ => by split; exact tableMass_nonneg hδ hη ht hn i T; exact le_rfl

omit [NeZero ℓ] in
theorem prod_rowWeight (η : Param ℓ) (τ : ℝ) :
    ∏ i, rowWeight x g h η τ i = swappedMass η τ x g h := by
  simp only [rowWeight, prod_mul_distrib, swappedMass, jointMass,
    Fintype.prod_prod_type, mul_assoc]

set_option maxHeartbeats 800000 in
theorem loadingAt_map (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) :
    (((Measure.pi (drawLaw η τ ν)).restrict (Set.univ.pi (fiber x g h))).map (loadingAt x)) =
      ENNReal.ofReal (swappedMass η τ x g h) • loadingLaw ν x := by
  have := drawLaw_prob (ν := ν) hδ hη ht hn
  let ρ (i : Fin n) := ENNReal.ofReal (rowWeight x g h η τ i) • ν (x i).1
  have hρ (i : Fin n) : IsFiniteMeasure (ρ i) := by
    constructor
    simp [ρ, ENNReal.ofReal_lt_top]
  trans Measure.pi ρ
  · symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (loadingAt_measurable x) (MeasurableSet.univ_pi hs),
      Measure.restrict_apply ((loadingAt_measurable x) (MeasurableSet.univ_pi hs))]
    have he : loadingAt x ⁻¹' Set.univ.pi s ∩ Set.univ.pi (fiber x g h) =
        Set.univ.pi (fun i => {a : Draw n ℓ | a.2.2.2 (x i).1 ∈ s i} ∩ fiber x g h i) := by
      ext a
      simp [loadingAt, forall_and]
    rw [he, Measure.pi_pi]
    exact prod_congr rfl fun i _ => drawLaw_row x g h hδ hη ht hn i (hs i)
  · refine Measure.pi_eq fun s _ => ?_
    rw [← prod_rowWeight, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      rowWeight_nonneg x g h hδ hη ht hn i)]
    simp only [ρ, loadingLaw, smul_apply, smul_eq_mul, prod_mul_distrib, Measure.pi_pi]

def piece (S : Set (Vertex n ℓ)) (u : State n ℓ) : Set (Fin n → Draw n ℓ) :=
  (loadingAt u.1 ⁻¹' ((fun b => (u,b)) ⁻¹' S)) ∩ Set.univ.pi (fiber u.1 u.2.1 u.2.2)

omit [NeZero ℓ] in
theorem piece_measurable {S : Set (Vertex n ℓ)} (hS : MeasurableSet S) (u : State n ℓ) :
    MeasurableSet (piece S u) :=
  ((loadingAt_measurable u.1) ((measurable_const.prodMk measurable_id) hS)).inter
    (MeasurableSet.univ_pi (fiber_measurable _ _ _))

omit [NeZero ℓ] in
theorem piece_mem (S : Set (Vertex n ℓ)) (u : State n ℓ) (a : Fin n → Draw n ℓ) :
    a ∈ piece S u ↔ sampler a ∈ S ∧ (sampler a).1 = u := by
  rcases u with ⟨x,g,h⟩
  rw [piece, Set.mem_inter_iff, fiber_iff]
  apply and_congr_left
  intro hu
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj hu |>.imp_right Prod.mk.inj
  rfl

omit [NeZero ℓ] in
theorem sampler_preimage (S : Set (Vertex n ℓ)) :
    sampler ⁻¹' S = ⋃ u, piece S u := by
  ext a
  simp [piece_mem]

omit [NeZero ℓ] in
theorem sampler_measurable : Measurable (sampler (n := n) (ℓ := ℓ)) := by
  intro S hS
  rw [sampler_preimage]
  exact MeasurableSet.iUnion (piece_measurable hS)

theorem piece_measure (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) {S : Set (Vertex n ℓ)} (hS : MeasurableSet S) :
    Measure.pi (drawLaw η τ ν) (piece S (x,g,h)) =
      ENNReal.ofReal (swappedMass η τ x g h) * conditional ν x g h S := by
  have hm : Measurable (fun b : Fin n → ℝ => ((x,g,h), b)) := by fun_prop
  have he := congrArg (fun μ : Measure (Fin n → ℝ) => μ ((fun b => ((x,g,h),b)) ⁻¹' S))
    (loadingAt_map (ν := ν) x g h hδ hη ht hn)
  rw [Measure.map_apply (loadingAt_measurable x) (hm hS),
    Measure.restrict_apply ((loadingAt_measurable x) (hm hS))] at he
  rw [conditional, Measure.map_apply hm hS]
  exact he

/-- Exact sampling of the swapped experiment by one independent block per vertex. -/
theorem sampler_preserving (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) :
    MeasurePreserving sampler (Measure.pi (drawLaw η τ ν)) (comparison n η τ ν) := by
  refine ⟨sampler_measurable, ?_⟩
  ext S hS
  have hd : Pairwise (Function.onFun Disjoint (piece S)) := by
    intro u v huv
    exact Set.disjoint_left.mpr fun a hu hv =>
      huv (((piece_mem S u a).mp hu).2.symm.trans ((piece_mem S v a).mp hv).2)
  rw [Measure.map_apply sampler_measurable hS, sampler_preimage,
    measure_iUnion hd (piece_measurable hS), tsum_fintype, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, piece_measure _ _ _ hδ hη ht hn hS,
    comparison, Path.experiment, sum_apply, smul_apply, smul_eq_mul]

theorem drawGraph_upper (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) : ∀ᵐ a ∂Measure.pi (drawLaw (n := n) η τ ν), Upper (drawGraph a) := by
  have hq := sampler_preserving (ν := ν) hδ hη ht hn
  have hm : MeasurableSet {v : Vertex n ℓ | Upper v.1.2.1} :=
    (show Measurable (fun v : Vertex n ℓ => v.1.2.1) by fun_prop)
      (t := {g : Graph n | Upper g}) (Set.to_countable _).measurableSet
  change ∀ᵐ a ∂Measure.pi (drawLaw η τ ν), Upper (sampler (n := n) a).1.2.1
  rw [← ae_map_iff hq.measurable.aemeasurable hm, hq.map_eq, ae_iff]
  simp only [comparison, experiment, sum_apply, smul_apply, smul_eq_mul]
  refine sum_eq_zero fun x _ => sum_eq_zero fun g _ => sum_eq_zero fun h _ => ?_
  by_cases hu : Upper g
  · have hmc : MeasurableSet {v : Vertex n ℓ | ¬Upper v.1.2.1} := hm.compl
    rw [conditional, Measure.map_apply (by fun_prop) hmc]
    simp [hu]
  · have hp := not_ne_iff.mp (mt (graph_support η τ (swapLabels x h) g) hu)
    simp [swappedMass, jointMass,hp]

end GraphClustering.Path.Basis
end
