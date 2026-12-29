module

public import GraphObserve
public import PathColorDPBits

/-! A fair-bit posterior draw for Theorem 4(i). The continuous seed is used only
in the proof. Each vertex gets a separate word and keeps its draw across all
candidate scales. Bound the disagreement before averaging over the observations. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace GraphClustering.GraphSample.BitPosterior
open Degree Inference Replicate
variable {ℓ n m p : ℕ} [NeZero ℓ]
/-- Each vertex uses a word of fair bits. Its size is chosen before any data. -/
abbrev Word (n : ℕ) := Path.Color.Word (n^3)

abbrev Bits (m n : ℕ) := Fin m → Fin n → Word n

def N (n : ℕ) := Fintype.card (Word n)

theorem N_eq (n : ℕ) : N n = 2 ^ Path.Color.width (n^3) := by
  simp [N,Word,Path.Color.Word]

theorem N_bounds (n : ℕ) : n^3+1 ≤ N n ∧ N n ≤ 2 * (n^3+1) := by
  rw [N_eq]
  have h := Path.Color.extra_le (n^3)
  unfold Path.Color.extra at h
  exact ⟨Path.Color.width_spec _, by omega⟩

instance (n : ℕ) : NeZero (N n) := ⟨by have := (N_bounds n).1; omega⟩

def coinLaw : Measure Bool := uniformOn Set.univ

instance coinLaw_prob : IsProbabilityMeasure coinLaw := by
  constructor
  rw [coinLaw, uniformOn_univ, Measure.count_univ]
  norm_num
  exact ENNReal.div_self (by norm_num) (by finiteness)

theorem coinLaw_mass (b : Bool) : coinLaw {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [coinLaw, uniformOn_univ]
  simp

def words (n : ℕ) : Measure (Word n) := iid (Path.Color.width (n^3)) coinLaw

instance words_prob (n : ℕ) : IsProbabilityMeasure (words n) := by
  unfold words iid
  infer_instance

def law (m n : ℕ) : Measure (Bits m n) := iid m (iid n (words n))

instance law_prob (m n : ℕ) : IsProbabilityMeasure (law m n) := by
  unfold law iid
  infer_instance

theorem words_mass (z : Word n) :
    words n {z} = ENNReal.ofReal (1 / (N n : ℝ)) := by
  have h : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  rw [words, iid, Measure.pi_singleton, ENNReal.ofReal_div_of_pos h]
  simp [coinLaw_mass, N_eq, ENNReal.inv_pow]

def q (n : ℕ) : Fin (N n) → ℝ := fun _ => 1 / (N n : ℝ)

theorem q_nonneg (n : ℕ) (i : Fin (N n)) : 0 ≤ q n i := by unfold q; positivity

theorem q_total (n : ℕ) : ∑ i, q n i = 1 := by
  have hn := NeZero.pos (N n)
  simp [q, ne_of_gt hn]

def index (n : ℕ) : Word n ≃ Fin (N n) := UniformBits.indexOfSize n _ (N_eq n)

def cell (n : ℕ) (u : ℝ) : Word n := (index n).symm (sample (q n) u)

def point (z : Word n) : ℝ := left (q n) (index n z)

theorem cell_preserving (n : ℕ) : MeasurePreserving (cell n) unit (words n) := by
  have hc : Measurable (cell n) :=
    (measurable_of_countable (index n).symm).comp (measurable_sample (q_nonneg n) (q_total n))
  refine ⟨hc, Measure.ext_of_singleton fun z => ?_⟩
  have he : cell n ⁻¹' {z} = sample (q n) ⁻¹' {index n z} := by
    ext u
    exact (index n).symm_apply_eq
  rw [Measure.map_apply hc (measurableSet_singleton z), he, words_mass]
  exact sample_mass (q_nonneg n) (q_total n) _

theorem cell_close (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    point (cell n u) ≤ u ∧ u < point (cell n u) + 1 / (N n : ℝ) := by
  obtain ⟨i,hi⟩ := strip_cover (q_total n) hu
  rw [point,cell,(index n).apply_symm_apply,sample_eq (q_nonneg n) hi]
  refine ⟨hi.1, hi.2.trans_eq ?_⟩
  rw [← show q n i = (1 : ℝ)/N n from rfl, ← right_sub_left (q n) i]
  ring

def edge (n : ℕ) (r : Fin ℓ → ℝ) (i : Fin ℓ) :=
  Set.Ico (left r i) (left r i + 1 / (N n : ℝ))

theorem sample_error (n : ℕ) {r : Fin ℓ → ℝ} (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i = 1) :
    unit {u | sample r (point (cell n u)) ≠ sample r u} ≤
      (ℓ:ℝ≥0∞) * ENNReal.ofReal (1 / (N n : ℝ)) := by
  have sub : {u | sample r (point (cell n u)) ≠ sample r u} ∩ Set.Ico 0 1 ⊆ ⋃ i, edge n r i := by
    intro u hu
    obtain ⟨i,hi⟩ := strip_cover ht hu.2
    have hh := cell_close n hu.2
    have hlt : point (cell n u) < left r i := by
      by_contra! he
      exact hu.1 ((sample_eq hr (i := i) ⟨he, hh.1.trans_lt hi.2⟩).trans (sample_eq hr hi).symm)
    exact Set.mem_iUnion.mpr ⟨i,hi.1,hh.2.trans (by gcongr)⟩
  have hr' : Measurable (fun u => point (cell n u)) :=
    (measurable_of_countable point).comp (cell_preserving n).measurable
  have hm : MeasurableSet {u | sample r (point (cell n u)) ≠ sample r u} :=
    (measurableSet_eq_fun ((measurable_sample hr ht).comp hr') (measurable_sample hr ht)).compl
  rw [unit,Measure.restrict_apply hm]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le ..).trans ?_)
  simp [edge,Real.volume_Ico]

def encode (u : Fin m → Seed n) : Bits m n := fun i j => cell n (u i j)

def decode (z : Bits m n) : Fin m → Seed n := fun i j => point (z i j)

theorem encode_preserving (m n : ℕ) :
    MeasurePreserving encode (iid m (coins n)) (law m n) :=
  iid_map (iid_map (cell_preserving n) n) m

def complete (F : Classes ℓ) (w : Data m n p × Bits m n) : GraphSearch.Obs m n p ℓ :=
  GraphSample.complete F (w.1, decode w.2)

theorem measurable_complete (F : Classes ℓ) :
    Measurable (complete (m := m) (n := n) (p := p) F) :=
  (GraphSample.measurable_complete F).comp
    (measurable_fst.prodMk ((measurable_of_countable decode).comp measurable_snd))

def cost (m n ℓ : ℕ) := ENNReal.ofReal ((m:ℝ) * n * ℓ / N n)

theorem cost_zero (m ℓ : ℕ) : Tendsto (fun n => cost m n ℓ) atTop (𝓝 0) := by
  unfold cost
  rw [← ENNReal.ofReal_zero]
  apply ENNReal.tendsto_ofReal
  have h : Tendsto (fun n : ℕ => (m:ℝ)*ℓ/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h₁ : n^2 ≤ N n := (Nat.pow_le_pow_right hn (show 2 ≤ 3 by decide)).trans
    ((Nat.le_succ _).trans (N_bounds n).1)
  have h₂ : (n:ℝ)^2 ≤ N n := by exact_mod_cast h₁
  have h₃ : (0:ℝ) < N n := lt_of_lt_of_le (by positivity) h₂
  rw [div_le_div_iff₀ h₃ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (m:ℝ)*ℓ)]

theorem disagreement (F : Classes ℓ) (y : Data m n p) :
    iid m (coins n) {u | complete F (y,encode u) ≠ GraphSample.complete F (y,u)} ≤ cost m n ℓ := by
  let V (i : Fin m) (j : Fin n) :=
    {t | sample (row F (y.1 i) j) (point (cell n t)) ≠ sample (row F (y.1 i) j) t}
  let E (i : Fin m) (j : Fin n) := (fun u : Fin m → Seed n => u i j) ⁻¹' V i j
  have hsub : {u | complete F (y,encode u) ≠ GraphSample.complete F (y,u)} ⊆ ⋃ i, ⋃ j, E i j := by
    intro u hu
    by_contra h
    have he (i : Fin m) : draw F (y.1 i) (decode (encode u) i) = draw F (y.1 i) (u i) := by
      funext j
      exact not_ne_iff.mp (fun hh => h (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j,hh⟩⟩))
    exact hu (Prod.ext (funext fun i => Prod.ext rfl (he i)) rfl)
  have hle (i : Fin m) (j : Fin n) :
      iid m (coins n) (E i j) ≤ (ℓ:ℝ≥0∞) * ENNReal.ofReal (1 / (N n : ℝ)) := by
    have hm := measurable_sample (row_nonneg F (y.1 i) j) (row_total F (y.1 i) j)
    have hV : MeasurableSet (V i j) := (measurableSet_eq_fun
      (hm.comp ((measurable_of_countable point).comp (cell_preserving n).measurable)) hm).compl
    have hpres : MeasurePreserving (fun u : Fin m → Seed n => u i j) (iid m (coins n)) unit :=
      (measurePreserving_eval (fun _ : Fin n => unit) j).comp
        (measurePreserving_eval (fun _ : Fin m => coins n) i)
    exact (hpres.measure_preimage hV.nullMeasurableSet).le.trans
      (sample_error n (row_nonneg F (y.1 i) j) (row_total F (y.1 i) j))
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le ..).trans
    ((sum_le_sum fun i _ => (measure_iUnion_fintype_le _ (E i)).trans
      (sum_le_sum fun j _ => hle i j)).trans_eq ?_))
  have hN : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  rw [cost, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_div_of_pos hN, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity)]
  simp [mul_assoc, div_eq_mul_inv]

/-- Quantizing all posterior uniforms adds at most m n ℓ / N to the
probability of any measurable event about the completed data. -/
theorem transfer (F : Classes ℓ) (μ : Measure (Data m n p)) [IsProbabilityMeasure μ]
    {E : Set (GraphSearch.Obs m n p ℓ)} (hE : MeasurableSet E) :
    (μ.prod (law m n)) (complete F ⁻¹' E) ≤
      (μ.prod (iid m (coins n))) (GraphSample.complete F ⁻¹' E) + cost m n ℓ := by
  have hp := (MeasurePreserving.id μ).prod (encode_preserving m n)
  have hv := measurable_complete F hE
  rw [← hp.measure_preimage hv.nullMeasurableSet,
    Measure.prod_apply (hp.measurable hv), Measure.prod_apply (GraphSample.measurable_complete F hE)]
  have he : Measurable (fun y => iid m (coins n) (Prod.mk y ⁻¹' (GraphSample.complete F ⁻¹' E))) :=
    measurable_measure_prodMk_left (GraphSample.measurable_complete F hE)
  rw [← show (∫⁻ _ : Data m n p, cost m n ℓ ∂μ) = cost m n ℓ by simp,
    ← lintegral_add_left he]
  refine lintegral_mono fun y => ?_
  let A := Prod.mk y ⁻¹' (GraphSample.complete F ⁻¹' E)
  let B := {u | complete F (y,encode u) ≠ GraphSample.complete F (y,u)}
  refine le_trans (measure_mono ?_) ((measure_union_le A B).trans
    (add_le_add le_rfl (disagreement F y)))
  intro u hu
  change complete F (y,encode u) ∈ E at hu
  by_cases h : complete F (y,encode u) = GraphSample.complete F (y,u)
  · exact Or.inl (show GraphSample.complete F (y,u) ∈ E from h ▸ hu)
  · exact Or.inr h

/-- Flip count includes one independent word at every vertex in every replicate. -/
def bitCount (m n : ℕ) := m*n*Path.Color.width (n^3)

theorem bitCount_le (m n : ℕ) : bitCount m n ≤ m*n^4 := by
  refine (Nat.mul_le_mul_left _ (Path.Color.width_le (n^3))).trans_eq ?_
  ring


end GraphClustering.GraphSample.BitPosterior
end
