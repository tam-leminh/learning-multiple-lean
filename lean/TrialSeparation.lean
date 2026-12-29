module

public import TrialChoice
public import TrialGraph
public import TrialRateGeometry
public import TrialRawTransfer
public import TrialSeed

/-! The witness is detected before any distant candidate can be accepted. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open Degree LocalLaw Inference

variable {ℓ n p k : ℕ} [NeZero ℓ] {F : Classes ℓ} {P : Population ℓ}
    {B₁ B₂ C D c l b Λ K r B R r₀ c₂ : ℝ} {t : Params}

def correct (F : Classes ℓ) (B₁ K Λ r : ℝ) (P : Population ℓ) (l : ℝ)
    (g : Graph n) (j : Option (Slot ℓ n)) :=
  let ξ := CandidateNet.fit F g
  dist ξ P.η ≤ K * CandidateNet.noise n ∧ InBox (F.δ/2) (F.R+1) ξ ∧
    ∃ i, j = some i ∧ keep F B₁ ξ i.2 ∧
      CandidateNet.gap P.η P.triple ξ (candidate ξ i.2) < 2*√r ∧
      1-3*r < level Λ i.1*l ∧ level Λ i.1*l ≤ 1+1.01*r

def chosen (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params)
    (y : View ℓ n p k B₂) (i : Slot ℓ n) :=
  scan F B₁ B₂ K Λ r t y.1.1 y.1.2 (Path.Color.bitDraws y.2.1) y.2.2.1 y.2.2.2 i

def Check (F : Classes ℓ) (B₁ B₂ K Λ r : ℝ) (t : Params) (P : Population ℓ)
    (l : ℝ) (y : View ℓ n p k B₂) (i : Slot ℓ n) :=
  let ξ := CandidateNet.fit F y.1.1
  let x := CandidateNet.gap P.η P.triple ξ (candidate ξ i.2)
  let u := level Λ i.1*l
  keep F B₁ ξ i.2 → u ≤ 1+1.01*r →
    (chosen F B₁ B₂ K Λ r t y i → x < 2*√r ∧ 1-3*r < u) ∧
    (x ≤ r → 1+r ≤ u → chosen F B₁ B₂ K Λ r t y i)

def mat (F : Classes ℓ) (B₂ : ℝ) (d : Base ℓ n p k B₂) (i : CandidateNet.Index ℓ n) :=
  Replicate.operator (GraphApprox.matrix F B₂ (Path.Color.bitDraws d.2)
    d.1.2.1.2.1 d.1.2.1.2.2 (candidate (CandidateNet.fit F d.1.2.1.2.1) i))

variable {d : Base ℓ n p k B₂}

theorem single_slot (h : Ready F B₁ B₂ Λ P l B K d)
    (ht : GoodTrial B t C c r₀ R) (hΛ : 1 ≤ Λ) (hl : 1 ≤ l)
    (hr : 0 < r) (hr' : r ≤ 1/100) (hscale : K * Path.scale n ≤ r)
    (hs : r ≤ r₀) (hR : R ≤ n*r^3) (hu : n*r^4 ≤ 1) (i : Slot ℓ n) :
    extraLaw ℓ n p {z | ¬ Check F B₁ B₂ K Λ r t P l (display P d z) i} ≤ cost C c n r := by
  let ξ := CandidateNet.fit F d.1.2.1.2.1
  let x := CandidateNet.gap P.η P.triple ξ (candidate ξ i.2)
  let σ := level Λ i.1
  have hσ := level_bounds hΛ i.1
  have hσ' : 0 ≤ σ := le_trans (by have := zero_lt_one.trans_le hΛ; positivity) hσ.1
  by_cases hk : keep F B₁ ξ i.2
  case neg =>
    refine le_trans (measure_mono (t := ∅) ?_) (by rw [measure_empty]; exact zero_le)
    intro z hz
    exact (hz fun hu => (hk hu).elim).elim
  by_cases hj : σ*l ≤ 1+1.01*r
  case neg =>
    refine le_trans (measure_mono (t := ∅) ?_) (by rw [measure_empty]; exact zero_le)
    intro z hz
    exact (hz fun _ hu => (hj hu).elim).elim
  obtain ⟨hi,he⟩ := h.inputs i.2 hk r hr (by linarith) hscale σ hσ.1 hσ.2 hj
  have hm := miss_le P d i hσ' hσ.2 t r (mat F B₂ d i.2)
  refine le_trans (measure_mono ?_) (hm.trans (ht.2.2.2.2 hr hs hR hu hi))
  intro z hz
  by_contra hno
  apply hz
  intro _ _
  constructor
  · intro hc
    have hh : ¬ far r ((spike P d σ).rate (mat F B₂ d i.2)) :=
      fun hfar => hno (Or.inl ⟨hfar,hc.2.2.2⟩)
    exact ⟨lt_of_not_ge fun hgap => hh (far_of_gap hr hr'
      (mul_nonneg hσ' (zero_le_one.trans hl)) hj he hgap),
      lt_of_not_ge fun hsmall => hh (small_coefficient hr hr' hsmall he)⟩
  · intro hx hu'
    have hn := near_of_gap hr hr' hu' hj he (sqrt_nonneg _) hx
    obtain ⟨hz',hf⟩ := h.screen i.2 hk
    exact ⟨hk,hz',hf,Classical.byContradiction fun hfail => hno (Or.inr ⟨hn,hfail⟩)⟩

theorem all_slots (h : Ready F B₁ B₂ Λ P l B K d)
    (ht : GoodTrial B t C c r₀ R) (hΛ : 1 ≤ Λ) (hl : 1 ≤ l)
    (hr : 0 < r) (hr' : r ≤ 1/100) (hscale : K * Path.scale n ≤ r)
    (hs : r ≤ r₀) (hR : R ≤ n*r^3) (hu : n*r^4 ≤ 1) :
    extraLaw ℓ n p {z | ¬ ∀ i, Check F B₁ B₂ K Λ r t P l (display P d z) i} ≤
      (↑(n+1) : ℝ≥0∞) * ↑(Fintype.card (CandidateNet.Index ℓ n)) * cost C c n r := by
  let E := fun i => {z | ¬ Check F B₁ B₂ K Λ r t P l (display P d z) i}
  refine (measure_mono (t := ⋃ i, E i) ?_).trans ((measure_iUnion_fintype_le _ _).trans
    ((sum_le_sum (fun i _ => single_slot h ht hΛ hl hr hr' hscale hs hR hu i)).trans_eq ?_))
  · intro z hz
    exact Set.mem_iUnion.mpr (not_forall.mp hz)
  · simp [Slot,nsmul_eq_mul]

theorem earliest (h : Ready F B₁ B₂ Λ P l B K d) (hΛ : 1 ≤ Λ) (hK : 1 ≤ K)
    (hn : 0 < n) (hr : 0 < r) (hscale : K*Path.scale n ≤ r)
    (hmesh : 100*Λ ≤ n*r) (hl : 1+1.01*r ≤ l) (hu : l ≤ Λ)
    {z : Extra ℓ n p} (hc : ∀ i, Check F B₁ B₂ K Λ r t P l (display P d z) i) :
    correct F B₁ K Λ r P l d.1.2.1.2.1 (pick F B₁ B₂ K Λ r t (display P d z)) := by
  obtain ⟨i,hi,hi',_⟩ := crossing hΛ hn hr hmesh hl hu
  obtain ⟨j,hj,hgap⟩ := h.existsNear
  have hs : Path.scale n ≤ r :=
    (le_mul_of_one_le_left (Replicate.scale_pos hn).le hK).trans hscale
  have ha := (hc (i,j) hj hi').2 (hgap.trans hs) hi
  obtain ⟨v,hv,hv',hv''⟩ := first_slot (chosen F B₁ B₂ K Λ r t (display P d z)) (i,j) ha
  have hvK := hv'.1
  have hcap : level Λ v.1*l ≤ 1+1.01*r :=
    (mul_le_mul_of_nonneg_right (level_mono hΛ _ i hv'') (by linarith : 0 ≤ l)).trans hi'
  obtain ⟨hgood,hlevel⟩ := (hc v hvK hcap).1 hv'
  exact ⟨h.fit,h.box,v,hv,hvK,hgood,hlevel,hcap⟩

end GraphClustering.TrialSearch
end
