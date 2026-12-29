module

public import ShortGaussianComparison
public import CycleScaleCritical

/-! One list entry gives one prefix coordinate per replicate. Control the
sum of their errors on the single coupling event from Lemma 22. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortGaussian

open GraphClustering.Cycle GaussianPath Coupling

variable {I : Type} [Fintype I] {m n p l : ℕ}
variable {A : I → Fin m → ScaleData n p} {v : I → ℕ} {C K b η : ℝ} {w : Steps l → I}

def coord (A : I → Fin m → ScaleData n p) (v : I → ℕ) (x : I × Fin m) :
    Coordinate (Fin n) (Fin p) :=
  let a := A x.1 x.2
  ⟨a.H,a.symmH,a.ν,a.strength,a.X,a.U,throughOrder (4^v x.1)⟩

def total (A : I → Fin m → ScaleData n p) (v : I → ℕ) (z : ScaleData.Sample m n p) (i : I) :=
  ScaleData.candidate (A i) (v i) z - cycleTime m (v i) - searchPenalty (v i)

def mean (A : I → Fin m → ScaleData n p) (v : I → ℕ) (i : I) :=
  ScaleData.center (A i) (v i)

def mistake (A : I → Fin m → ScaleData n p) (v : I → ℕ) (w : Steps l → I) (b : ℝ) :=
  {z | ∃ i, mean A v i ≤ b ∧ ∀ j, total A v z (w j) ≤ total A v z i}

omit [Fintype I] in
theorem prefix_eq (A : I → Fin m → ScaleData n p) (v : I → ℕ) (i : I) (hi : v i ≤ l)
    (z : ScaleData.Sample m n p) :
    (∑ r, shifted (4^l) (coord A v) Prod.snd z (i,r)) =
      total A v z i + cycleTime m (v i) + searchPenalty (v i) - mean A v i := by
  unfold total mean ScaleData.candidate ScaleData.center
  rw [show ∀ a b c : ℝ, a - b - c + b + c = a by intros; ring, ← sum_sub_distrib]
  refine sum_congr rfl fun r _ => ?_
  have hh : 4^(v i) ≤ (4:ℕ)^l := Nat.pow_le_pow_right (by decide) hi
  rw [shifted, Coordinate.centered, Coordinate.value]
  change weightedScore _ (throughOrder (4^v i)) _ _ -
    weightedMean _ (throughOrder (4^v i)) _ = _
  rw [GaussianPath.truncate hh, Replicate.short_mean hh]
  rfl

theorem mistake_measurable (hv : ∀ i, v i ≤ l) (A : I → Fin m → ScaleData n p)
    (w : Steps l → I) (b : ℝ) : MeasurableSet (mistake A v w b) := by
  have hm (i : I) : Measurable (fun z => total A v z i) := by
    have he : (fun z => total A v z i) = fun z =>
        (∑ r, shifted (4^l) (coord A v) Prod.snd z (i,r)) -
          cycleTime m (v i) - searchPenalty (v i) + mean A v i := by
      funext z
      rw [prefix_eq A v i (hv i)]
      ring
    rw [he]
    exact (((measurable_fun_sum _ fun r _ =>
      (measurable_pi_apply (i,r)).comp (mshifted _ _ _)).sub measurable_const).sub
        measurable_const).add measurable_const
  simp only [mistake, Set.ofPred_exists, Set.ofPred_forall, Set.ofPred_and]
  exact MeasurableSet.iUnion fun i => (MeasurableSet.const _).inter
    (MeasurableSet.iInter fun j => measurableSet_le (hm _) (hm i))

def threshold (m : ℕ) : ℝ := 1 / m

theorem threshold_pos (hm : 0 < m) : 0 < threshold m := by unfold threshold; positivity

omit [Fintype I] in
theorem summed (hm : 0 < m) {z : Sources (Fin m) (Fin p) n (4^l)}
    (hz : z ∉ failure (4^l) (coord A v) Prod.snd (threshold m))
    (i : I) (hi : v i ≤ l) :
    |total A v z.1 i + cycleTime m (v i) + searchPenalty (v i) - mean A v i -
      GaussianPath.compare (4^l) (coord A v) z.2 i| ≤ 1 := by
  rw [← prefix_eq A v i hi, GaussianPath.compare, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (threshold m) ?_).trans_eq ?_)
  · intro r _
    exact (le_max_left _ _).trans (le_of_not_gt fun he => hz ⟨(i,r),he⟩)
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,threshold]
  field_simp

omit [Fintype I] in
theorem mistake_cover (hm : 0 < m) (hv : ∀ i, v i ≤ l)
    (hw : ∀ j, v (w j) = j.val)
    (hnear : ∀ j, cycleTime m j.val - C ≤ mean A v (w j)) (b : ℝ) :
    Prod.fst ⁻¹' mistake A v w b ⊆ failure (4^l) (coord A v) Prod.snd (threshold m) ∪
      Prod.snd ⁻¹' bad (GaussianPath.compare (4^l) (coord A v)) w (drift l C)
        (fun i => cycleTime m (v i)) (fun i => searchPenalty (v i)) b := by
  rintro z ⟨i,hi,hwinner⟩
  by_cases hz : z ∈ failure (4^l) (coord A v) Prod.snd (threshold m)
  · exact .inl hz
  refine .inr ⟨i,fun j => ?_⟩
  have hlo := (abs_le.mp (summed hm hz (w j) (hv _))).1
  rw [hw j] at hlo
  have hhi := (abs_le.mp (summed hm hz i (hv i))).2
  dsimp only [drift]
  linarith only [hlo,hhi,hi,hwinner j,hnear j]

theorem mistake_bound [NeZero n] [DecidableEq I]
    {d : ℕ} {R B : ℝ} (hm : 0 < m) (hd : m = 2*d) (hl : 0 < l)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hR : 0 < R) (hp : PathBound m R)
    (hv : ∀ i, v i ∈ Icc 1 l)
    (hc : ∀ j ∈ Icc 1 l, ((univ.filter fun i => v i = j).card:ℝ) ≤ B*((2:ℝ)^j)^d)
    (hw : ∀ j, v (w j) = j.val)
    (hnear : ∀ j, cycleTime m j.val - C ≤ mean A v (w j))
    (hpos : ∀ i j r, 0 ≤ Path.innerTrace (A i r).H (A j r).H)
    (hscore : ScoreBounds (4^l) K 1 (log n) (coord A v) Prod.snd)
    (hlog : 2 ≤ log n) (hη : 0 < η) (hb : 0 ≤ b) :
    (ScaleData.law m n p).real (mistake A v w b) ≤
      cost K (Fintype.card (I × Fin m)) (cycleError (4^l) n (log n)) η (threshold m) +
      riskFactor m R C B * (1+b) / √(l:ℝ) := by
  obtain ⟨ρ,hρ,hfail⟩ := simultaneous hscore (by simpa using hlog) hη
  have hprob : IsProbabilityMeasure (blocks (Fin m) n (Fin p)) := blocks_prob _ _ _
  have hj : Joint (blocks (Fin m) n (Fin p)) (noise (Source m n (4^l))) ρ := hρ
  have := hj.prob
  have hv' (i) := (mem_Icc.mp (hv i)).2
  have hg : Regular (noise (Source m n (4^l))) (GaussianPath.compare (4^l) (coord A v)) v m :=
    comparison_regular (fun i => Nat.pow_le_pow_right (by decide) (hv' i))
      (fun _ _ => rfl) (fun i r => (A i r).traceH) hpos
  have hf : MeasurePreserving Prod.fst ρ (ScaleData.law m n p) := ⟨measurable_fst,hj.left⟩
  have hs : MeasurePreserving Prod.snd ρ (noise (Source m n (4^l))) := ⟨measurable_snd,hj.right⟩
  rw [← hf.measureReal_preimage (mistake_measurable hv' A w b).nullMeasurableSet]
  refine (measureReal_mono (mistake_cover hm hv' hw hnear b)).trans
    ((measureReal_union_le _ _).trans (add_le_add (hfail _ (threshold_pos hm)) ?_))
  rw [hs.measureReal_preimage (bad_measurable (compare_meas _ _) _ _ _ _ _).nullMeasurableSet]
  exact hg.bad_le hd hl hC hB hR hp hv hc w hw hb

end GraphClustering.ShortGaussian
end
