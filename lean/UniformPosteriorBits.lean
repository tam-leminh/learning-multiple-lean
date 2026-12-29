module

public import GraphBitPosterior

/-! Binary indexing and midpoint sampling. Rounding boundaries only occurs
in the coupling proof. The algorithm uses the value of the bits directly. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace GraphClustering.UniformPosterior
open Degree Inference Replicate GraphSample
open GraphSample.BitPosterior (Word Bits N N_eq N_bounds q q_total q_nonneg words words_mass cost)
variable {ℓ n m p : ℕ} [NeZero ℓ]

def rank : {d : ℕ} → (Fin d → Bool) → ℕ
  | 0, _ => 0
  | d+1, z => 2 * rank (d := d) (Fin.tail z) + (if z 0 then 1 else 0)

theorem rank_lt {d : ℕ} (z : Fin d → Bool) : rank z < 2^d := by
  induction d with
  | zero => simp [rank]
  | succ d ih =>
    rw [rank, pow_succ]
    specialize ih (Fin.tail z)
    split <;> omega

theorem rank_injective (d : ℕ) : Function.Injective (@rank d) := by
  induction d with
  | zero => exact fun _ _ _ => funext fun i => Fin.elim0 i
  | succ d ih =>
    intro z w h
    rw [rank,rank] at h
    have ha : z 0 = w 0 ∧ rank (Fin.tail z) = rank (Fin.tail w) := by
      cases hz : z 0 <;> cases hw : w 0 <;> simp [hz,hw] at h ⊢ <;> omega
    funext i
    refine Fin.cases ha.1 (fun j => ?_) i
    exact congrFun (ih ha.2) j

def index (n : ℕ) : Word n ≃ Fin (N n) :=
  Equiv.ofBijective (fun z => ⟨rank z, by rw [N_eq]; exact rank_lt z⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => rank_injective _ (congrArg Fin.val h), by simp [N]⟩)

def cell (n : ℕ) (u : ℝ) : Word n := (index n).symm (sample (q n) u)

def point (z : Word n) : ℝ := ((rank z:ℝ) + 1/2) / (N n : ℝ)

theorem cell_preserving (n : ℕ) : MeasurePreserving (cell n) unit (words n) := by
  have hc : Measurable (cell n) :=
    (measurable_of_countable (index n).symm).comp (measurable_sample (q_nonneg n) (q_total n))
  refine ⟨hc, Measure.ext_of_singleton fun z => ?_⟩
  have he : cell n ⁻¹' {z} = sample (q n) ⁻¹' {index n z} := by
    ext u
    exact (index n).symm_apply_eq
  rw [Measure.map_apply hc (measurableSet_singleton z), he, words_mass]
  exact sample_mass (q_nonneg n) (q_total n) _

theorem point_mem (z : Word n) : point z ∈ Set.Ico (0:ℝ) 1 := by
  have h : (rank z : ℝ) + 1 ≤ N n := by
    exact_mod_cast (show rank z + 1 ≤ N n from (index n z).isLt)
  have hn : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  unfold point
  refine ⟨by positivity, (div_lt_one hn).mpr ?_⟩
  linarith

theorem cell_close (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    (rank (cell n u) : ℝ) ≤ u * N n ∧ u * N n < (rank (cell n u) : ℝ) + 1 := by
  obtain ⟨i,hi⟩ := strip_cover (q_total n) hu
  have hleft : left (q n) i = (i.val:ℝ)/N n := by
    simp [left,q,Fin.card_Iio,div_eq_mul_inv]
  have hright : right (q n) i = ((i.val:ℝ)+1)/N n := by
    rw [add_div,← hleft,← show q n i = (1:ℝ)/N n from rfl,← right_sub_left (q n) i]
    ring
  change (↑(index n (cell n u)).val : ℝ) ≤ _ ∧ _ < (↑(index n (cell n u)).val : ℝ) + 1
  rw [cell,(index n).apply_symm_apply,sample_eq (q_nonneg n) hi]
  have hn : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  rw [← div_le_iff₀ hn,← lt_div_iff₀ hn,← hleft,← hright]
  exact hi

private def boundary (n : ℕ) (t : ℝ) : ℝ := (⌈t * N n - 1/2⌉:ℝ) / N n

private theorem boundary_close (n : ℕ) (t : ℝ) :
    |boundary n t - t| ≤ 1 / (2 * N n : ℝ) := by
  have hn : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  have hl := Int.le_ceil (t * N n - 1/2)
  have hu := Int.ceil_lt_add_one (t * N n - 1/2)
  unfold boundary
  rw [abs_le]
  generalize (⌈t * N n - 1/2⌉ : ℝ) = z at hl hu ⊢
  constructor <;> field_simp <;> linarith

private theorem boundary_iff (n : ℕ) (t : ℝ) {u : ℝ} (hu : u ∈ Set.Ico (0:ℝ) 1) :
    u < boundary n t ↔ point (cell n u) < t := by
  have hn : (0:ℝ) < N n := by exact_mod_cast NeZero.pos (N n)
  obtain ⟨hl, hr⟩ := cell_close n hu
  rw [boundary,point,lt_div_iff₀ hn,div_lt_iff₀ hn,← lt_sub_iff_add_lt]
  let z : ℤ := ⌈t * N n - 1/2⌉
  have hz : ((rank (cell n u)):ℤ) < z ↔ (rank (cell n u) : ℝ) < t * N n - 1/2 := by
    rw [show z = ⌈t * N n - 1/2⌉ from rfl,Int.lt_ceil,Int.cast_natCast]
  rw [← hz]
  constructor
  · intro h
    exact_mod_cast (hl.trans_lt h : (rank (cell n u) : ℝ) < z)
  · intro h
    apply hr.trans_le
    exact_mod_cast (show (rank (cell n u):ℤ) + 1 ≤ z by omega)

private def edge (n : ℕ) (t s : ℝ) := Set.Ico (min t (boundary n s)) (max t (boundary n s))

/-- The same per-vertex loss as for exact left-endpoint rounding. A midpoint
leaves half a cell of slack to approximate each cumulative probability. -/
theorem sample_error (n : ℕ) {r s : Fin ℓ → ℝ} (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i = 1)
    (hs : ∀ i, 0 ≤ s i) (hv : ∑ i, s i = 1)
    (hc : ∀ i, |right s i - right r i| ≤ 1 / (2 * N n : ℝ)) :
    unit {u | sample s (point (cell n u)) ≠ sample r u} ≤
      (ℓ:ℝ≥0∞) * ENNReal.ofReal (1 / (N n : ℝ)) := by
  have sub : {u | sample s (point (cell n u)) ≠ sample r u} ∩ Set.Ico 0 1 ⊆
      ⋃ i, edge n (right r i) (right s i) := by
    intro u hu
    obtain ⟨i,hi⟩ := strip_cover ht hu.2
    obtain ⟨j,hj⟩ := strip_cover hv (point_mem (cell n u))
    refine Set.mem_iUnion.mpr ?_
    rcases lt_trichotomy i j with h|h|h
    · have hl := le_of_not_gt (mt (boundary_iff n (right s i) hu.2).mp
        (not_lt.mpr ((right_le_left hs h).trans hj.1)))
      exact ⟨i,(min_le_right _ _).trans hl,hi.2.trans_le (le_max_left _ _)⟩
    · exact (hu.1 ((sample_eq hs hj).trans (h ▸ (sample_eq hr hi).symm))).elim
    · exact ⟨j,(min_le_left _ _).trans ((right_le_left hr h).trans hi.1),
        ((boundary_iff n _ hu.2).mpr hj.2).trans_le (le_max_right _ _)⟩
  have hr' : Measurable (fun u => point (cell n u)) :=
    (measurable_of_countable point).comp (cell_preserving n).measurable
  have hm : MeasurableSet {u | sample s (point (cell n u)) ≠ sample r u} :=
    (measurableSet_eq_fun ((measurable_sample hs hv).comp hr') (measurable_sample hr ht)).compl
  rw [unit,Measure.restrict_apply hm]
  refine (measure_mono sub).trans ((measure_iUnion_fintype_le ..).trans ?_)
  calc
    _ ≤ ∑ _ : Fin ℓ, ENNReal.ofReal (1/(N n:ℝ)) := by
      refine sum_le_sum fun i _ => ?_
      rw [edge, Real.volume_Ico, max_sub_min_eq_abs]
      refine ENNReal.ofReal_le_ofReal ((abs_sub_le _ (right s i) _).trans ?_)
      refine (add_le_add (boundary_close n _) (hc i)).trans_eq ?_
      ring
    _ = _ := by simp

end GraphClustering.UniformPosterior
end
