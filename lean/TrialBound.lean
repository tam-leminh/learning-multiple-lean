module

public import TrialStart

/-! The two-regime testing error at fixed dimension. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {d : Regime n p} {b ψ c : ℝ}

theorem accounting (m n : ℝ≥0∞) (hm : m ≤ n) (T : ℝ≥0∞) :
    4*T + (12*m*T + ((m+1)^2*T + ((m+1)^2*(2*T) + m*(12*m*T+2*T)))) ≤
      20*(n+1)^3*T := by
  refine le_trans (le_add_of_nonneg_right (show 0 ≤ (5*m^2+20*m+13)*T from zero_le)) ?_
  convert (show 20*(m+1)^2*T ≤ 20*(n+1)^3*T from ?_) using 1
  · ring
  have h₁ : (m+1)^2 ≤ (n+1)^2 := by gcongr
  have h₂ : (n+1)^2 ≤ (n+1)^3 := by
    rw [show (n+1)^3 = (n+1)^2*(n+1) by ring]
    exact le_mul_of_one_le_right' (by simp)
  exact mul_le_mul_left (mul_le_mul_right (h₁.trans h₂) _) _

def wrong (d : Regime n p) (b : ℝ) : Set (Sample n p) :=
  {z | (far d.r d.σ ∧ Success d z b) ∨ (near d.r d.σ ∧ ¬ Success d z b)}

theorem wrong_bound (h : Rates d b ψ c) (hs : SignalBounds d (sphere d.ppos) (1/100)) :
    (trial d (sphere d.ppos)).law (wrong d b) ≤ cost 20 c n d.r := by
  let e := sphere d.ppos
  by_cases hne : far d.r d.σ ∨ near d.r d.σ
  · let q := decide (near d.r d.σ)
    have hq : band q d.r d.σ := by
      unfold band q
      split
      · simpa using ‹decide (near d.r d.σ) = true›
      · exact hne.resolve_right (by simpa using ‹¬ decide (near d.r d.σ) = true›)
    let A := {z | ¬ |alignAt d e 0 z| < b/20*d.r}
    let B := {z | ¬ Recursion d e (1/100) z}
    let C := {z | ¬ Tight d e z q b}
    let D := {z | ¬ Mild d e z b}
    let E := {z | ¬ Accurate d e z b}
    have hsub : wrong d b ⊆ A ∪ (B ∪ (C ∪ (D ∪ E))) := by
      intro z hz
      by_contra hbad
      simp only [A,B,C,D,E,Set.mem_union,Set.mem_ofPred_eq,not_or,not_not] at hbad
      obtain ⟨h₀,hr,ht,hm,he⟩ := hbad
      rcases hz with ⟨hf,hy⟩|⟨hn,hy⟩
      · have hn : ¬ near d.r d.σ := by
          intro hn
          unfold far at hf
          linarith [hn.1,d.rpos]
        rw [show q = false by simp [q,hn]] at ht
        exact far_reject h.toCalibrated hf hr ht h₀ he hy
      rw [show q = true by simp [q,hn]] at ht
      exact hy (near_accept h.toCalibrated hn hr ht h₀ hm he)
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    refine le_trans (add_le_add (start_small h)
      ((measure_union_le _ _).trans (add_le_add (hs.recursion.trans (charge_bound h))
        ((measure_union_le _ _).trans (add_le_add (tight_tail h hq)
          ((measure_union_le _ _).trans (add_le_add (mild_tail h) (accurate_tail h hs)))))))) ?_
    refine (accounting _ (n:ℝ≥0∞) (by exact_mod_cast d.nbig.le) _).trans_eq ?_
    rw [cost, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 20),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
    simp [tail,mass,mul_assoc]
  · have hzero : wrong d b = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ hz => hne (Or.imp And.left And.left hz))
    rw [hzero,measure_empty]
    exact zero_le

theorem success_measurable (d : Regime n p) (b : ℝ) : MeasurableSet {z | Success d z b} := by
  simp only [Success,Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j ∈ range (d.m / width d.r)
  · simp only [hj,true_and]
    have hm := mstatistic (measurable_const (a := d.K))
      (measurable_fst (α := E p) (β := Rect n p)) (measurable_snd.add (measurable_const (a := d.a.mat)))
      (block d.r j)
    exact measurableSet_lt measurable_const hm
  simp [hj]

theorem wrong_measurable (d : Regime n p) (b : ℝ) : MeasurableSet (wrong d b) := by
  have h := success_measurable d b
  change MeasurableSet (({_z : Sample n p | far d.r d.σ} ∩ {z | Success d z b}) ∪
    ({_z : Sample n p | near d.r d.σ} ∩ {z | Success d z b}ᶜ))
  refine (MeasurableSet.inter ?_ h).union (MeasurableSet.inter ?_ h.compl)
  · by_cases hf : far d.r d.σ <;> simp [hf]
  · by_cases hn : near d.r d.σ <;> simp [hn]

theorem fixed_bound (h : Rates d b ψ c) (hs : SignalBounds d (sphere d.ppos) (1/100)) :
    law n p {z | (start z.1,z.2) ∈ wrong d b} ≤ cost 20 c n d.r := by
  exact ((normalized_law d.ppos).measure_preimage
    (wrong_measurable d b).nullMeasurableSet).le.trans (wrong_bound h hs)

end GraphClustering.TrialSearch
end
