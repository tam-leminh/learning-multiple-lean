module

public import BoundaryRateUpper

/-! A lower bound at one positive tolerance suffices to match both upper rates uniformly in the aspect band. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.GraphSample

open Inference LocalLaw

variable {ℓ m n p : ℕ} {F : Classes ℓ} {g : Cube.Given}
variable {b l t c C : ℝ}

def TailLower (F : Classes ℓ) (g : Cube.Given) (m : ℕ) (b t : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
    ENNReal.ofReal (c / √(log n)) ≤ tail F g m n p 1 t

def Matching (F : Classes ℓ) (g : Cube.Given) (m : ℕ) (b t : ℝ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
    tail F g m n p 1 t ∈ Set.Icc (ENNReal.ofReal (c / √(log n)))
      (ENNReal.ofReal (C / √(log n))) ∧
    mse F g m n p 1 ∈ Set.Icc (ENNReal.ofReal (c / √(log n)))
      (ENNReal.ofReal (C / √(log n)))

theorem mse_lower (ht : 0 < t) (h : TailLower F g m b t) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ p, Probe.Side n p b →
      ENNReal.ofReal (c / √(log n)) ≤ mse F g m n p 1 := by
  obtain ⟨c,hc,hq⟩ := h
  refine ⟨t ^ 2 * c, by positivity,?_⟩
  filter_upwards [hq] with n hn p hp
  exact mse_ge_of_tail_ge ht.le (hn p hp)

theorem matching_of_lower [NeZero ℓ] [NeZero m] (hm : m = 2 * Cube.dimension ℓ g)
    (hb : 1 ≤ b) (ht : 0 < t) (h : TailLower F g m b t) :
    Matching F g m b t := by
  obtain ⟨a,ha,ha'⟩ := mse_lower ht h
  obtain ⟨c,hc,hc'⟩ := h
  obtain ⟨A,hA,hA'⟩ := mse_upper F g hm hb
  obtain ⟨C,_,hC'⟩ := tail_upper F g hm hb ht
  refine ⟨min a c, max A C, lt_min ha hc, hA.trans_le (le_max_left _ _),?_⟩
  filter_upwards [ha',hc',hA',hC'] with n h1 h2 h3 h4 p hp
  have mono : Monotone (fun x : ℝ => ENNReal.ofReal (x / √(log n))) :=
    fun _ _ he => ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right he (sqrt_nonneg _))
  exact ⟨⟨(mono (min_le_right _ _)).trans (h2 p hp), (h4 p hp).trans (mono (le_max_right _ _))⟩,
    ⟨(mono (min_le_left _ _)).trans (h1 p hp), (h3 p hp).trans (mono (le_max_left _ _))⟩⟩

end GraphClustering.GraphSample
end
