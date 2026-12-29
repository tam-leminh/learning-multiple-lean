module

public import MatrixSearchGeneralBound

/-! The conditional comparison only needs a maximizing listed score, with zero available. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical ENNReal Topology RealInnerProductSpace
namespace GraphClustering.GraphSweep

open GraphClustering.Cycle SearchLimit Replicate MatrixSearch MatrixSearch.General

variable {I Ω : Type} {m n p d J : ℕ} {C K l ε α δ Q : ℝ} {levels : ℕ → ℝ}
  {s : General.Setup I Ω m n p} {xs : List (ℕ × I × ℝ)}


def objective (m : ℕ) (V : ℕ → I → Ω → ℝ) (a : ℕ × I × ℝ) (y : Ω) : ℝ × ℝ :=
  (V a.1 a.2.1 y - cycleTime m a.1 - searchPenalty a.1, a.2.2)

/-- Ties favor the first packet. The zero option follows all packets. -/
def answer (m : ℕ) (V : ℕ → I → Ω → ℝ) (xs : List (ℕ × I × ℝ)) (y : Ω) : ℝ :=
  (General.select (objective m V) xs y).2

theorem measurable_answer [MeasurableSpace Ω] (m : ℕ) (V : ℕ → I → Ω → ℝ)
    (xs : List (ℕ × I × ℝ)) (hv : ∀ j i, Measurable (V j i)) :
    Measurable (answer m V xs) := by
  have h (a : ℕ × I × ℝ) : Measurable (objective m V a) :=
    (((hv a.1 a.2.1).sub measurable_const).sub measurable_const).prodMk measurable_const
  exact (General.select_measurable h xs).snd

def Listed (s : General.Setup I Ω m n p) (xs : List (ℕ × I × ℝ)) : Prop :=
  ∀ y j e v, (j,e,v) ∈ xs ↔
    j ∈ Icc 1 (searchHorizon n) ∧ e ∈ s.entries j ∧ v = s.report j e y

theorem winner (h : Listed s xs) (y : Ω) :
    ∃ r : ℝ, 0 ≤ r ∧
      (∀ j ∈ Icc 1 (searchHorizon n), ∀ g ∈ s.entries j,
        s.score j g y - cycleTime m j - searchPenalty j ≤ r) ∧
      ((r = 0 ∧ answer m s.score xs y = 0) ∨ ∃ j ∈ Icc 1 (searchHorizon n), ∃ g ∈ s.entries j,
        r = s.score j g y - cycleTime m j - searchPenalty j ∧
        answer m s.score xs y = s.report j g y) := by
  let f := objective m s.score
  refine ⟨(General.select f xs y).1, General.select_nonneg _ _ _, ?_, ?_⟩
  · exact fun j hj g hg => General.select_dominates f xs y (j,g,s.report j g y)
      ((h y j g _).mpr ⟨hj,hg,rfl⟩)
  rcases General.select_chosen f xs y with hz | ⟨⟨j,g,v⟩,hm,he⟩
  · exact Or.inl ⟨congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  obtain ⟨hj,hg,hv⟩ := (h y j g v).mp hm
  exact Or.inr ⟨j,hj,g,hg,congrArg Prod.fst he,(congrArg Prod.snd he).trans hv⟩

def error (s : General.Setup I Ω m n p) (xs : List (ℕ × I × ℝ)) (a : ℝ) :
    Set (ScaleData.Sample m n p) :=
  s.observe ⁻¹' {y | a < |answer m s.score xs y - s.truth|}

theorem early (v : Verified s d J C K l ε) (h : Listed s xs) {t : ℝ}
    (hQ : 0 < Q) (hd : s.detects Q α t) {best : ℕ → I}
    (hb : ∀ j ∈ Icc 1 J, best j ∈ s.entries j) :
    error s xs (exp (-α*t)) ⊆
      earlyWinner m (upperSplit α (log (2*Q)) t) J (searchHorizon n)
        s.shells s.value (fun j => s.value j (best j)) := by
  intro z hz
  change exp (-α*t) < |answer m s.score xs (s.observe z) - s.truth| at hz
  obtain ⟨r, _, hw, hwin⟩ := winner h (s.observe z)
  refine ⟨r, ?_, ?_⟩
  · intro j hj
    exact hw j (mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans v.horizon⟩)
      _ (hb j hj)
  rcases hwin with hz' | ⟨j, hj, g, hg, he, ht⟩
  · exact Or.inl hz'.1
  rw [ht] at hz
  exact Or.inr ⟨j,hj,shell j (s.dist j g),mem_range.mpr (Nat.lt_succ_of_le (shell_le _ _)),
    shell_early j (v.geometry j hj g hg).2.1 hQ (hd z j hj g hg hz),
    g, mem_filter.mpr ⟨hg, rfl⟩, he⟩

theorem search_bound (hm : 0 < m) (hd : m = 2*d)
    (ht : Tendsto levels atTop (𝓝 1)) (hK : 1 ≤ K) (hC : 2 ≤ C) (hQ : 0 < Q)
    (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p] {I Ω : Type} (s : General.Setup I Ω m n p)
      (_ : I) {l ε : ℝ}, Verified s d (last (levels n) n) C K l ε →
      s.detects Q α (clock (levels n) n) →
      ∀ xs, Listed s xs →
      (ScaleData.law m n p).real (error s xs (exp (-α * clock (levels n) n))) <
        (2 / π) * arcsin √α + δ := by
  have hC' : 0 < C := by linarith
  have he := early_winner_bound hm hd ht hK (by positivity : 0 ≤ C^2/2)
    (by positivity : 0 ≤ C * 2^d) hα hα' (log (2*Q)) hδ
  filter_upwards [he] with n hn
  intro p _ I Ω s fallback l ε v hv xs hl
  obtain ⟨best, hbest, hmatch⟩ := v.best fallback
  have h := hn s.shells s.value (fun j => s.value j (best j)) s.G v.aspect v.symm v.tr2 v.tr4
    v.count_shells (v.all hC) hmatch
  let _ : IsProbabilityMeasure (ScaleData.law m n p) := Coupling.blocks_prob (Fin m) n (Fin p)
  exact (measureReal_mono (early v hl hQ hv hbest)).trans_lt h

end GraphClustering.GraphSweep
end
