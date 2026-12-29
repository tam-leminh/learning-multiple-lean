module

public import PathWalkAux

/-! Partition the independent draws by their realized labels and graph.
The law of the auxiliary tables on each part is the original product law
times the exact probability of that part, including parts of mass zero. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk

open MeasureTheory Degree GraphClustering.Path.Basis Finset
open scoped ENNReal

variable {n ℓ : ℕ} {η : Param ℓ} {Q : Fin ℓ → Measure ℝ} {δ R τ : ℝ}
    (x : Fin n → Label ℓ) (g : Graph n)

def cellRow (i : Fin n) : Set (Draw n ℓ) :=
  {x i} ×ˢ {T | ∀ j, T (j, x i, x j) = g (i,j)} ×ˢ Set.univ

def cell : Set (Fin n → Draw n ℓ) := Set.univ.pi (cellRow x g)

theorem cell_measurable : MeasurableSet (cell x g) :=
  MeasurableSet.univ_pi fun _ => (measurableSet_singleton _).prod
    ((Set.to_countable _).measurableSet.prod MeasurableSet.univ)

theorem cell_iff (a : Fin n → Draw n ℓ) :
    a ∈ cell x g ↔ lbl a = x ∧ drawGraph a = g := by
  simp only [cell, Set.mem_univ_pi, cellRow, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, Set.mem_univ, and_true]
  constructor
  · intro ha
    refine ⟨funext fun i => (ha i).1, ?_⟩
    funext ⟨i,j⟩
    change (a i).2.1 (j, (a i).1, (a j).1) = _
    rw [(ha i).1, (ha j).1]
    exact (ha i).2 j
  · rintro ⟨rfl,rfl⟩ i
    exact ⟨rfl, fun _ => rfl⟩

theorem sum_cell_restrict (μ : Measure (Fin n → Draw n ℓ)) :
    μ = ∑ x, ∑ g, μ.restrict (cell x g) := by
  ext S hS
  let t (p : (Fin n → Label ℓ) × Graph n) := S ∩ cell p.1 p.2
  have hd : Pairwise (Function.onFun Disjoint t) := by
    intro p q hpq
    refine Set.disjoint_left.mpr fun a ha hb => hpq ?_
    obtain ⟨hx,hg⟩ := (cell_iff _ _ _).mp ha.2
    obtain ⟨hx',hg'⟩ := (cell_iff _ _ _).mp hb.2
    exact Prod.ext (hx.symm.trans hx') (hg.symm.trans hg')
  have he : S = ⋃ p, t p := by
    ext a
    simp [t, cell_iff]
  calc
    μ S = μ (⋃ p, t p) := congrArg μ he
    _ = _ := by
      rw [measure_iUnion hd (fun _ => hS.inter (cell_measurable _ _)), tsum_fintype,
        Fintype.sum_prod_type]
      simp only [sum_apply, Measure.restrict_apply hS, t]

def cellRowMass (η : Param ℓ) (τ : ℝ) (i : Fin n) :=
  labelWeight η (x i) * ∏ j, coin (edgeRate η τ x (i,j)) (g (i,j))

def cellMass (η : Param ℓ) (τ : ℝ) :=
  (∏ i, labelWeight η (x i)) * ∏ e, coin (edgeRate η τ x e) (g e)

theorem cellMass_eq_prod (η : Param ℓ) (τ : ℝ) :
    cellMass x g η τ = ∏ i, cellRowMass x g η τ i := by
  simp only [cellMass, cellRowMass, prod_mul_distrib, Fintype.prod_prod_type]

theorem cellRowMass_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (i : Fin n) : 0 ≤ cellRowMass x g η τ i := by
  unfold cellRowMass
  refine mul_nonneg (div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)) ?_
  rw [← tableMass_row η τ i x g]
  refine sum_nonneg fun T _ => ?_
  split
  · exact tableMass_nonneg hδ hη ht hn i T
  · exact le_rfl

theorem cellMass_nonneg (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) : 0 ≤ cellMass x g η τ := by
  rw [cellMass_eq_prod]
  exact prod_nonneg fun i _ => cellRowMass_nonneg x g hδ hη ht hn i

theorem cellMass_zero (η : Param ℓ) (τ : ℝ) (hg : ¬ Upper g) :
    cellMass x g η τ = 0 := by
  have hp := not_ne_iff.mp (mt (graph_support η τ x g) hg)
  simp [cellMass, hp]

variable [NeZero ℓ] [∀ i, IsProbabilityMeasure (Q i)]

theorem cellRow_law (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (i : Fin n) (S : Set (AuxRow n ℓ)) :
    drawLaw η τ Q i ({a | a.2.2 ∈ S} ∩ cellRow x g i) =
      ENNReal.ofReal (cellRowMass x g η τ i) * auxRowLaw η Q S := by
  classical
  have := posteriorLaw_prob (n := n) hδ hη
  have := atomLaw_prob (tableMass_nonneg hδ hη ht hn i) (tableMass_total η τ i)
  have hh (u) : 0 ≤ labelWeight η u := div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)
  have he : {a : Draw n ℓ | a.2.2 ∈ S} ∩ cellRow x g i =
      {x i} ×ˢ {T | ∀ j, T (j, x i, x j) = g (i,j)} ×ˢ S := by
    ext a
    simp [cellRow, and_comm, and_left_comm]
  rw [he, drawLaw, Measure.prod_prod, Measure.prod_prod, atomLaw_single hh,
    atomLaw_apply (tableMass_nonneg hδ hη ht hn i), cellRowMass, ENNReal.ofReal_mul (hh _),
    ← tableMass_row η τ i x g, mul_assoc]
  rfl

/-- Restriction and projection onto all posterior and loading tables. -/
theorem auxAt_map_cell (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) :
    ((Measure.pi (drawLaw η τ Q)).restrict (cell x g)).map auxAt =
      ENNReal.ofReal (cellMass x g η τ) • auxLaw η Q := by
  have := drawLaw_prob (ν := Q) hδ hη ht hn
  have := auxRowLaw_prob (n := n) (Q := Q) hδ hη
  let ρ (i : Fin n) := ENNReal.ofReal (cellRowMass x g η τ i) • auxRowLaw (n := n) η Q
  have hρ (i : Fin n) : IsFiniteMeasure (ρ i) := by
    constructor
    simp [ρ, ENNReal.ofReal_lt_top]
  trans Measure.pi ρ
  · symm
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply auxAt_measurable (MeasurableSet.univ_pi hs),
      Measure.restrict_apply (auxAt_measurable (MeasurableSet.univ_pi hs))]
    have he : auxAt ⁻¹' Set.univ.pi s ∩ cell x g =
        Set.univ.pi (fun i => {a : Draw n ℓ | a.2.2 ∈ s i} ∩ cellRow x g i) := by
      ext a
      simp [auxAt, cell, forall_and]
    rw [he, Measure.pi_pi]
    exact prod_congr rfl fun i _ => cellRow_law x g hδ hη ht hn i (s i)
  · refine Measure.pi_eq fun s _ => ?_
    rw [cellMass_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      cellRowMass_nonneg x g hδ hη ht hn i)]
    simp only [ρ, auxLaw, smul_apply, smul_eq_mul, prod_mul_distrib, Measure.pi_pi]

theorem auxAt_preserving (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) :
    MeasurePreserving auxAt (Measure.pi (drawLaw η τ Q)) (auxLaw (n := n) η Q) := by
  have := drawLaw_prob (ν := Q) hδ hη ht hn
  have := auxRowLaw_prob (n := n) (Q := Q) hδ hη
  have := posteriorLaw_prob (n := n) hδ hη
  have := atomLaw_prob (p := labelWeight η)
    (fun _ => div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num)) (label_total hη)
  refine ⟨auxAt_measurable, (Measure.pi_eq ?_).symm⟩
  intro s hs
  have he : auxAt ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => (Set.univ : Set (Label ℓ)) ×ˢ
        (Set.univ : Set (EdgeTable n ℓ)) ×ˢ s i) := by
    ext a
    simp [auxAt]
  rw [Measure.map_apply auxAt_measurable (MeasurableSet.univ_pi hs), he, Measure.pi_pi]
  refine prod_congr rfl fun i _ => ?_
  have := atomLaw_prob (tableMass_nonneg hδ hη ht hn i) (tableMass_total η τ i)
  rw [drawLaw, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ,
    one_mul, one_mul]
  rfl

theorem auxAt_support (hδ : 0 < δ) (hη : InBox δ R η) (ht : |τ| ≤ 1)
    (hn : 2*R^2/δ ≤ n) (hQ : ∀ j, ∀ᵐ b ∂(Q j), b ∈ Set.Icc (0:ℝ) 2) :
    ∀ᵐ a ∂Measure.pi (drawLaw (n := n) η τ Q), ∀ i j, (auxAt a i).2 j ∈ Set.Icc (0:ℝ) 2 :=
  (auxAt_preserving hδ hη ht hn).quasiMeasurePreserving.ae (auxLaw_support hδ hη hQ)

end GraphClustering.Path.Walk
end
