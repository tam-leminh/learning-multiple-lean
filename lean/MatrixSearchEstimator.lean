module

public import MatrixSearchUpper
public import MatrixSearchGeneralData
public import MatrixGeoLower

/-! The actual estimator, including known-strength side information, and its risk.
All extra matrices are ignored by retaining the first two or four replicates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit GraphClustering.Replicate GraphClustering.Three GraphClustering.MatrixGeo GraphClustering.MatrixInputs GraphClustering.Inference
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch

variable {m n p : ℕ} {C b α δ : ℝ} {known : Bool} {v : ℝ} {θ : Law}
variable {r : Rows n} {L : ℕ → Finset Law}
variable {k : ℕ}

/-- All randomized estimators in the original observation space. -/
abbrev Rule (m : ℕ) :=
  Option ℝ → ∀ n p : ℕ, Rows n → Estimator (View Unit m n p)

def info (known : Bool) (θ : Law) : Option ℝ := if known then some θ.ν else none

theorem info_admissible (known : Bool) (θ : Law) :
    Admissible known ((info known θ).getD 0) θ := by
  intro h
  subst known
  rfl

def risk (known : Bool) (f : Rule m) (b : ℝ) (n : ℕ) (t : ℝ) :=
  ⨆ p, ⨆ _ : Probe.Side n p b, ⨆ r : Rows n, ⨆ θ : Law,
    1 - chance (fun a => groupView r a m p) Law.target t (f (info known θ) n p r) θ

def Uniform (known : Bool) (f : Rule m) : Prop :=
  ∀ b : ℝ, 1 ≤ b → ∀ t : ℝ, 0 < t → Tendsto (fun n => risk known f b n t) atTop (𝓝 0)

def Consistent (known : Bool) (m : ℕ) : Prop := ∃ f : Rule m, Uniform known f

theorem groupView_probability (r : Rows n) (θ : Law) (m p : ℕ) :
    IsProbabilityMeasure (groupView r θ m p) :=
  (view_kernel (θ := fun _ : Unit => θ) measurable_const r m p).2 ()

theorem groupView_first (r : Rows n) (θ : Law) (p : ℕ) (h : k ≤ m) :
    MeasurePreserving (General.firstView h) (groupView r θ m p) (groupView r θ k p) := by
  let _ := group_probability p n
  exact General.observe_first (groupSource p n) h (mM r θ measurable_fst measurable_snd)

def applyLists (h : k ≤ m) (r : Rows n) (L : ℕ → Finset Law) :
    Estimator (View Unit m n p) :=
  deterministic (estimate r L ∘ General.firstView h)
    ((measurable_estimate r L).comp (General.measurable_firstView h))

theorem applyLists_error (h : k ≤ m) (r : Rows n) (θ : Law)
    (p : ℕ) (L : ℕ → Finset Law) (t : ℝ) :
    1 - chance (fun a => groupView r a m p) Law.target t (applyLists h r L) θ =
      groupView r θ k p (error r θ L t) := by
  let _ := groupView_probability r θ m p
  unfold applyLists
  rw [General.deterministic_error]
  exact (groupView_first r θ p h).measure_preimage
    (measurable_error r θ L t).nullMeasurableSet

/-- The entire rule is fixed before the choice of aspect bound and tolerance. -/
def procedure (known : Bool) (m : ℕ) (h : 2 * dimension known ≤ m) : Rule m :=
  fun given _ _ r => applyLists h r (nets known (given.getD 0))

theorem procedure_risk (known : Bool) (m : ℕ) (h : 2 * dimension known ≤ m)
    (n : ℕ) (b t : ℝ) :
    risk known (procedure known m h) b n t ≤
      listRisk known (2 * dimension known) b 10000 n t := by
  refine iSup_le fun p => iSup_le fun hs => iSup_le fun r => iSup_le fun θ => ?_
  rw [procedure, applyLists_error]
  exact error_le_listRisk _ hs r (deterministic_lists _ _ _) (info_admissible known θ) t

theorem procedure_curve (known : Bool) (m : ℕ) (h : 2 * dimension known ≤ m)
    (hb : 1 ≤ b) (hα : 0 < α) (hα' : α < 1) :
    limsup (fun n : ℕ => risk known (procedure known m h) b n (exp (-α * (log n/6)))) atTop ≤
      ENNReal.ofReal ((2 / π) * arcsin √α) := by
  refine le_trans ?_ (lemma7_ii (known := known) rfl hb 10000 hα hα')
  exact limsup_le_limsup (Eventually.of_forall fun n => procedure_risk known m h n b _)

theorem proposition6_upper (known : Bool) (m : ℕ) (h : 2 * dimension known ≤ m) :
    Uniform known (procedure known m h) := by
  intro b hb t ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (list_consistency (known := known) rfl hb 10000 ht) (fun _ => bot_le)
    (fun n => procedure_risk known m h n b t)

theorem risk_lower (known : Bool) (f : Rule m) (hs : Probe.Side n p b)
    (r : Rows n) (θ : Law) (t : ℝ) :
    1 - chance (fun a => groupView r a m p) Law.target t (f (info known θ) n p r) θ ≤
      risk known f b n t :=
  le_iSup_of_le p (le_iSup_of_le hs (le_iSup_of_le r (le_iSup_of_le θ le_rfl)))

theorem Uniform.success {f : Rule m} (hu : Uniform known f)
    (hb : 1 ≤ b) {N P : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hs : ∀ᶠ k in atTop, Probe.Side (N k) (P k) b) (rows : ∀ k, Rows (N k))
    (θ : ℕ → Law) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => chance (fun a => groupView (rows k) a m (P k)) Law.target t
      (f (info known (θ k)) (N k) (P k) (rows k)) (θ k)) atTop (𝓝 1) := by
  let u (k : ℕ) := chance (fun a => groupView (rows k) a m (P k)) Law.target t
    (f (info known (θ k)) (N k) (P k) (rows k)) (θ k)
  have h : Tendsto (fun k => 1 - u k) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hu b hb t ht).comp hN) (Eventually.of_forall fun _ => bot_le) ?_
    exact hs.mono fun k hk => risk_lower known f hk (rows k) (θ k) t
  have h1 (k : ℕ) : u k ≤ 1 := by
    let _ := fun a => groupView_probability (rows k) a m (P k)
    exact chance_one (ν := fun a => groupView (rows k) a m (P k)) _ _ _ _
  have hh := ENNReal.Tendsto.sub (tendsto_const_nhds (x := 1)) h (Or.inr ENNReal.zero_ne_top)
  simpa only [tsub_zero, ENNReal.sub_sub_cancel ENNReal.one_ne_top (h1 _)] using hh

theorem uniform_squares {f : Rule m} (hu : Uniform known f) :
    ConsistentOnSquares known m := by
  refine ⟨fun u k => f u (3*k) (3*k) (balancedRows k), ?_⟩
  intro θ _ t ht
  exact hu.success le_rfl square_sizes square_side balancedRows (fun _ => θ) ht

theorem proposition6_iff (known : Bool) (m : ℕ) :
    Consistent known m ↔ 2 * dimension known ≤ m := by
  constructor
  · exact fun ⟨_, hf⟩ => count_necessary (uniform_squares hf)
  · exact fun h => ⟨procedure known m h, proposition6_upper known m h⟩

/-- Proposition 6. Uniform consistency requires and is attained by two independent
matrices with known strength and four with unknown strength. -/
theorem proposition6 :
    IsLeast {m | Consistent true m} 2 ∧ IsLeast {m | Consistent false m} 4 := by
  have h (known : Bool) :
      IsLeast {m | Consistent known m} (2 * dimension known) :=
    ⟨(proposition6_iff _ _).mpr le_rfl, fun m hm => (proposition6_iff known m).mp hm⟩
  exact ⟨h true, h false⟩

end GraphClustering.MatrixSearch
end
