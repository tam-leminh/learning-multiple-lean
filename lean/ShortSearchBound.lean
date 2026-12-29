module

public import ShortSearchSelect

/-! Conditional risk for a selected profile under the verified score and
packing inequalities, including every tolerance between zero and one. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open GraphClustering.Cycle Replicate ShortGaussian MatrixSearch

variable {I Ω : Type} {m n p d J l j : ℕ} {C K a ε b r : ℝ}
variable {s : General.Setup I Ω m n p} {g : I}

def error (s : General.Setup I Ω m n p) (l : ℕ) (r : ℝ) :=
  {z | r < (pick m l s.entries s.score (s.observe z)).elim 1 (fun i => s.dist i.1 i.2)}

theorem profile_mistake (hs : General.Verified s d J C K a ε) (hC : 2 ≤ C)
    (hl : l ≤ J) (hl' : 0 < l) (hr : 0 < r) (w : Steps l → Item l s.entries) :
    error s l r ⊆ mistake (data s l) level w (farMean m C r) := by
  intro z hz
  have hne : Nonempty (Item l s.entries) :=
    ⟨w ⟨1,mem_Icc.mpr ⟨le_rfl,hl'⟩⟩⟩
  obtain ⟨i,hi,hw⟩ := pick_wins m l s.entries s.score hne (s.observe z)
  simp only [error,Set.mem_ofPred_eq,hi,Option.elim_some] at hz
  refine ⟨i,far hs hC (level_valid hs hl i) (entry_mem i) hr hz,?_⟩
  intro j
  rw [total_eq hs hl, total_eq hs hl]
  exact hw _

theorem conditional (hm : 0 < m) (hd : m = 2*d) (hK : 1 ≤ K) (hC : 2 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} [NeZero p] {I Ω : Type}
      {a ε : ℝ} {s : General.Setup I Ω m n p},
      General.Verified s d (last 1 n) C K a ε →
      (∀ i j : Item (stop d n) s.entries, ∀ r,
        0 ≤ Path.innerTrace (data s (stop d n) i r).H (data s (stop d n) j r).H) →
      ∀ r : ℝ, 0 < r → r ≤ 1 →
        (ScaleData.law m n p).real (error s (stop d n) r) ≤
          D * (1 + log (1/r)) / √(clock 1 n) := by
  have hc : 0 ≤ C := by linarith
  obtain ⟨D,hD,hmain⟩ := finite_search hm hd hK
    (by positivity : 0 ≤ C * 2^d) (slack_nonneg m C)
  have hA := slack_nonneg m C
  refine ⟨D * (1 + slack m C + m),by positivity,?_⟩
  filter_upwards [hmain,stop_eventually d] with n he ht
  intro p _ I Ω a ε s hs hpos r hr hr'
  have hl := ht.2.2.1
  obtain ⟨w,hw,hnear⟩ := witnesses hs hl
  have hh := he (data s _) level w level_mem (card_valid hs hl) hw hnear
    hpos hs.aspect (hyp_valid hs hl hK) _ (farMean_nonneg m C hr hr')
  have : IsProbabilityMeasure (ScaleData.law m n p) := Coupling.blocks_prob _ _ _
  refine (measureReal_mono (profile_mistake hs hC hl ht.2.1 hr w)).trans (hh.trans ?_)
  rw [mul_assoc D]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (farMean_bound m C hr hr') hD)
    (sqrt_nonneg _)

end GraphClustering.ShortSearch
end
