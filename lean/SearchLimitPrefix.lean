module

public import SearchLimitCoupling
public import Corollary23

/-! From the simultaneous coupling in Corollary 23 to a joint law for all prefix sums. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal Classical
namespace GraphClustering.SearchLimit

open GraphClustering.Cycle GraphClustering.Coupling

variable {m n J M : ℕ} {κ : Type} [Fintype κ] {δ : ℝ}


abbrev PrefixArray (m n J : ℕ) (κ : Type) := Fin (J+1) × Fin m → Coordinate (Fin n) κ

def centered (A : PrefixArray m n J κ) (i : ℕ) (z : Blocks (Fin m) n κ) :=
  pad (centeredSum A Fin.val z) i

def pure (A : PrefixArray m n J κ) (i : ℕ) (z : Blocks (Fin m) n κ) :=
  pad (pureSum A Fin.val z) i

def vectorSum {Ω : Type} (X : Ω → Fin (J+1) × Fin m → ℝ) (i : ℕ) (z : Ω) :=
  pad (J := J) (fun j => ∑ r : Fin m, X z (j,r)) i

theorem vectorSum_meas {Ω : Type} [MeasurableSpace Ω] {X : Ω → Fin (J+1) × Fin m → ℝ}
    (hx : Measurable X) (i : ℕ) : Measurable (vectorSum X i) :=
  ((measurable_pi_apply i).comp (pad_meas J)).comp (Measurable.of_eval fun j =>
    measurable_fun_sum _ fun r _ => (measurable_pi_apply (j,r)).comp hx)

theorem vectorSum_close {Ω : Type} {x : Ω} {X : Ω → Fin (J+1) × Fin m → ℝ}
    {Y : Fin (J+1) × Fin m → ℝ} (h : ∀ i, |X x i - Y i| ≤ 1) (i : ℕ) :
    |vectorSum X i x - pad (J := J) (fun j => ∑ r : Fin m, Y (j,r)) i| ≤ m := by
  unfold vectorSum pad
  rw [← Finset.sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact (Finset.sum_le_sum (fun r _ => h (_,r))).trans_eq (by simp)

theorem prefix_match [NeZero n] {A : PrefixArray m n J κ}
    (hp : Prefix M A Fin.val) {ρ : Measure (Sources (Fin m) κ n M)} (hρ : Coupled ρ)
    (hf : ρ.real (Coupling.failure M A Prod.snd 1) ≤ δ)
    {X : Blocks (Fin m) n κ → Fin (J+1) × Fin m → ℝ}
    (hx : X = shifted M A Prod.snd ∨ X = plain M A Prod.snd) :
    Matched m J (blocks (Fin m) n κ) (vectorSum X) m δ := by
  have hm : Measurable X := by
    rcases hx with rfl|rfl
    · exact mshifted _ _ _
    · exact mplain _ _ _
  let _ := Coupling.Joint.prob hρ
  have hg : Measurable (fun z : Sources (Fin m) κ n M => GaussianPath.compare M A z.2) :=
    (compare_meas M A).comp measurable_snd
  let G := fun z : Sources (Fin m) κ n M => (z.1,GaussianPath.compare M A z.2)
  have hb : HasLaw Prod.snd (noise (comparisonIndex (Fin n) (Fin m) M)) ρ :=
    ⟨measurable_snd.aemeasurable,hρ.right⟩
  refine ⟨vectorSum_meas hm, ρ.map G, ⟨(Measure.fst_map_prodMk measurable_fst hg).trans hρ.left,
    (Measure.snd_map_prodMk measurable_fst hg).trans (hp.law.comp hb).map_eq⟩,?_⟩
  rw [measureReal_def,Measure.map_apply (measurable_fst.prodMk hg) (failure_meas (vectorSum_meas hm) _ _),
    ← measureReal_def]
  refine (measureReal_mono ?_).trans hf
  rintro z ⟨i,_,hi⟩
  by_contra hn
  apply hi.not_ge
  refine vectorSum_close (Y := comparisonGaussian M A Prod.snd z.2) ?_ i
  intro j
  have hh := max_le_iff.mp (le_of_not_gt (fun h => hn ⟨j,h⟩) :
    max |shifted M A Prod.snd z.1 j - comparisonGaussian M A Prod.snd z.2 j|
      |plain M A Prod.snd z.1 j - comparisonGaussian M A Prod.snd z.2 j| ≤ 1)
  rcases hx with rfl|rfl
  · exact hh.1
  · exact hh.2

theorem prefix_match_both [NeZero n] {A : PrefixArray m n J κ}
    (hp : Prefix M A Fin.val) {ρ : Measure (Sources (Fin m) κ n M)} (hρ : Coupled ρ)
    (hf : ρ.real (Coupling.failure M A Prod.snd 1) ≤ δ) :
    Matched m J (blocks (Fin m) n κ) (centered A) m δ ∧
    Matched m J (blocks (Fin m) n κ) (pure A) m δ := by
  have hc : centered A = vectorSum (shifted M A Prod.snd) := by
    funext i z
    exact (hp.centered z ⟨min i J,Nat.lt_succ_of_le (min_le_right i J)⟩).symm
  have hp' : pure A = vectorSum (plain M A Prod.snd) := by
    funext i z
    exact (hp.pure z ⟨min i J,Nat.lt_succ_of_le (min_le_right i J)⟩).symm
  rw [hc,hp']
  exact ⟨prefix_match hp hρ hf (Or.inl rfl),prefix_match hp hρ hf (Or.inr rfl)⟩

end GraphClustering.SearchLimit
end
