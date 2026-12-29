module

public import PropOneNullMove
public import PropOneNullReward

/-! Separate the likelihoods by their latent sign samples. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
open ProbabilityTheory GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe
open GraphClustering.Angular GraphClustering.Likelihood GraphClustering.PairCount
namespace GraphClustering.Recovery

variable {n p ℓ : ℕ} {δ T K H b y ε : ℝ} {P : Population ℓ}
variable {w v : E p} {g : Graph n} {a : Aux n ℓ} {x j : Draw n ℓ} {z t : Loads n}
variable {U : Set (Vertex n ℓ)}


def labelCase (s : Spins n) : Extra n p ℓ :=
  fun _ _ r => if marks r.1.2.1 = s then 1 else 0

theorem good_label (s : Spins n) : Good (labelCase (p := p) (ℓ := ℓ) s) := by
  intro g a
  exact (measurable_of_countable (fun x : Draw n ℓ =>
    if marks x = s then (1:ℝ≥0∞) else 0)).comp measurable_fst.snd.fst

def signL (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ) (r : Obs n p ℓ) (s : Spins n) :=
  extend (L P U H (labelCase s)) r

theorem signL_meas [NeZero ℓ] (P : Population ℓ) (hU : MeasurableSet U) (H : ℝ)
    (s : Spins n) : Measurable (fun r : Obs n p ℓ => signL P U H r s) :=
  mextend (mL P hU H (good_label s))

theorem signL_total (P : Population ℓ) (U : Set (Vertex n ℓ)) (H : ℝ) (r : Obs n p ℓ) :
    ∑ s, signL P U H r s ≤ extend (L P U H 1) r := by
  obtain ⟨_ | ⟨g,a⟩,Y⟩ := r
  · simp [signL,Likelihood.extend]
  change ∑ s, L P U H (labelCase s) g a Y ≤ L P U H 1 g a Y
  let F (s : Spins n) (w : E p) (m : Mark n ℓ) := termOne P U H (labelCase s) g a ((w,m),Y)
  refine (move_integral (μ := stdGaussian (E p))
    (fun s w => ∫⁻ m, F s w m ∂postLaw P (degree g))).trans (lintegral_mono fun w => ?_)
  refine (move_integral (μ := postLaw P (degree g)) (fun s => F s w)).trans
    (lintegral_mono fun m => ?_)
  simp [F,termOne,labelCase]

def other (ε : ℝ) (i : Spins n × Spins n) : Extra n p ℓ :=
  if ε < overlap i.1 i.2 then labelCase i.2 else 0

theorem good_other (ε : ℝ) (i : Spins n × Spins n) :
    Good (other (p := p) (ℓ := ℓ) ε i) := by
  unfold other
  split
  · exact good_label _
  · exact fun _ _ => measurable_zero

def pairCase (ε : ℝ) (i : Spins n × Spins n) : Test n p ℓ :=
  both (labelCase i.1) (other ε i)

theorem pairCase_sum (ε : ℝ) (g : Graph n) (a : Aux n ℓ) (x j : Draw n ℓ)
    (r : Likelihood.Record n p) : ∑ i, pairCase ε i g a x j r ≤ bad ε g a x j r := by
  rw [sum_eq_single (marks x,marks j)]
  · by_cases h : ε < overlap (marks x) (marks j) <;>
      simp [bad,pairCase,Likelihood.both,other,h,labelCase]
  · rintro ⟨s,t⟩ _ ht
    by_cases hs : marks x = s
    · subst s
      have ht' : marks j ≠ t := fun h => ht (by rw [h])
      by_cases h : ε < overlap (marks x) t <;>
        simp [pairCase,Likelihood.both,other,h,labelCase,ht']
    · simp [pairCase,Likelihood.both,labelCase,hs]
  · simp

theorem tail_int [NeZero ℓ] (hU : MeasurableSet U) (hp : 1 < p) {C r : ℝ}
    (hc : Comparison P P U U H C r p) (ε : ℝ) :
    (∫⁻ q, tailMass (signL P U H q) ε ∂base P n p) ≤
      ∫⁻ y, angleDensity P P U U H (bad (p := p) ε) y := by
  let f (i : Spins n × Spins n) (q : Obs n p ℓ) :=
    signL P U H q i.1 * extend (L P U H (other ε i)) q
  have hm (i : Spins n × Spins n) : Measurable (f i) :=
    (signL_meas P hU H i.1).mul (mextend (mL P hU H (good_other ε i)))
  have he (q : Obs n p ℓ) : tailMass (signL P U H q) ε = ∑ i, f i q := by
    rw [tailMass,Fintype.sum_prod_type]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    by_cases ho : ε < overlap s t
    · simp [f,other,ho,signL]
    · obtain ⟨_ | ⟨g,a⟩,Y⟩ := q <;> simp [f,other,ho,Likelihood.extend,L,termOne]
  simp_rw [he]
  rw [lintegral_finsetSum _ fun i _ => hm i]
  refine le_trans ?_ (angle_sum P hU H hp (pairCase ε) (bad ε)
    (fun i => both_valid (good_label i.1) (good_other ε i)) (bad_valid ε) (pairCase_sum ε))
  exact (sum_congr rfl fun i _ => hc.product _ _ (good_label i.1) (good_other ε i)).le

theorem tail_meas [NeZero ℓ] (P : Population ℓ) (hU : MeasurableSet U) (H ε : ℝ) :
    Measurable (fun q : Obs n p ℓ => tailMass (signL P U H q) ε) := by
  refine Finset.measurable_fun_sum _ fun s _ => Finset.measurable_fun_sum _ fun t _ => ?_
  by_cases h : ε < overlap s t
  · simp only [h,ite_true]
    exact (signL_meas P hU H s).mul (signL_meas P hU H t)
  · simp only [h,ite_false]
    exact measurable_zero

end GraphClustering.Recovery
end
