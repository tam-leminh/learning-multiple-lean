module

public import UniformPosteriorBits
public import UniformExp

/-! The fitted posterior and its arithmetic midpoint sampler. The number of
terms in the exponential approximation covers even the crude n² degree bound. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
namespace GraphClustering.UniformPosterior
open Degree Inference Replicate GraphSample
open GraphSample.BitPosterior (Word Bits N N_eq N_bounds q q_total q_nonneg words words_mass cost)
open NetEval (approxPosterior approxAvg err)
variable {ℓ n m p : ℕ} [NeZero ℓ]

def Large (R : ℝ) (n : ℕ) : Prop := 2 ≤ n ∧ |R| < (n:ℝ)

theorem eventually_large (R : ℝ) : ∀ᶠ n : ℕ in atTop, Large R n :=
  (eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |R|))

variable {R : ℝ}

theorem Large.pos (h : Large R n) : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) h.1

theorem Large.sq (h : Large R n) : R < ((n^2:ℕ) : ℝ) := by
  have he : n ≤ n^2 := Nat.le_self_pow (by decide) _
  exact ((le_abs_self R).trans_lt h.2).trans_le (by exact_mod_cast he)

theorem Large.err_le (h : Large R n) : err (n^2) 4 R ≤ 1 / (n:ℝ)^6 := by
  have hn := h.pos
  have he : R^2 ≤ (n:ℝ)^2 := by nlinarith [sq_abs R,h.2,abs_nonneg R]
  unfold err
  push_cast
  exact (div_le_div_of_nonneg_right he (by positivity : 0 ≤ ((n:ℝ)^2)^4)).trans_eq
    (by field_simp)

theorem Large.half_cell (h : Large R n) : err (n^2) 4 R ≤ 1 / (2 * N n : ℝ) := by
  have hn : 8 ≤ n^3 := Nat.pow_le_pow_left h.1 3
  have hu : 2 * N n ≤ n^6 := by
    rw [show 6 = 3+3 by decide,pow_add]
    nlinarith [(N_bounds n).2]
  have hp := NeZero.pos (N n)
  exact h.err_le.trans (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hu))

def weights (F : Classes ℓ) (g : Graph n) (i : Fin n) : Fin ℓ → ℝ :=
  approxPosterior (n^2) 4 (CandidateNet.fit F g) (degree g i)

theorem weights_ok (F : Classes ℓ) (hn : Large (F.R+1) n) (g : Graph n) (i : Fin n) :
    (∀ j, 0 ≤ weights F g i j) ∧ ∑ j, weights F g i j = 1 ∧
    ∀ j, |right (weights F g i) j - right (row F g i) j| ≤ 1 / (2 * N n : ℝ) := by
  have hη := CandidateNet.fit_box F hn.pos g
  have hδ := half_pos F.positive
  refine ⟨fun j => (NetEval.approxPosterior_bounds hδ hη hn.sq (by decide : 0 < 4) _ j).1.le,
    NetEval.approxPosterior_sum hδ hη hn.sq (by decide : 0 < 4) _,fun j => ?_⟩
  let v (a : Fin ℓ) : ℝ := if a ≤ j then 1 else 0
  have he := NetEval.approxAvg_error hδ hη hn.sq (by decide : 0 < 4)
    (v := v) (U := 1) (fun a => by simp [v]; split <;> norm_num)
    (fun a => by simp [v]; split <;> norm_num) (degree g i)
  have hf : univ.filter (fun a => a ≤ j) = Iic j := by ext; simp
  simp only [approxAvg,avg,v,mul_ite,mul_one,mul_zero,← sum_filter,hf] at he
  exact he.trans hn.half_cell

/-- Compare the midpoint with every cumulative mass and select the first
larger mass. The fallback is immaterial when the probabilities sum to one. -/
def chooseLabel (r : Fin ℓ → ℝ) (u : ℝ) : Fin ℓ :=
  let S := univ.filter fun j => u < right r j
  if h : S.Nonempty then S.min' h else 0

theorem chooseLabel_eq {r : Fin ℓ → ℝ} {u : ℝ} (hr : ∀ i, 0 ≤ r i) (ht : ∑ i, r i = 1)
    (hu : u ∈ Set.Ico (0:ℝ) 1) : chooseLabel r u = sample r u := by
  obtain ⟨i,hi⟩ := strip_cover ht hu
  let S := univ.filter fun j => u < right r j
  have he : i ∈ S := mem_filter.mpr ⟨mem_univ _,hi.2⟩
  have hs : S.Nonempty := ⟨i,he⟩
  rw [chooseLabel, sample_eq hr hi, dite_eq_left hs]
  refine le_antisymm (min'_le _ _ he) (le_of_not_gt fun h => ?_)
  exact ((mem_filter.mp (S.min'_mem hs)).2).not_ge ((right_le_left hr h).trans hi.1)

def draw (F : Classes ℓ) (g : Graph n) (z : Fin n → Word n) (i : Fin n) :=
  chooseLabel (weights F g i) (point (z i))

theorem draw_eq (F : Classes ℓ) (hn : Large (F.R+1) n) (g : Graph n)
    (z : Fin n → Word n) (i : Fin n) :
    draw F g z i = sample (weights F g i) (point (z i)) := by
  obtain ⟨hr, ht, _⟩ := weights_ok F hn g i
  exact chooseLabel_eq hr ht (point_mem _)

end GraphClustering.UniformPosterior
end
