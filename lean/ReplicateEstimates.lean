module

public import ReplicateWindow

/-! Finite-sample product estimates under explicit numerical inequalities. The second restriction is arbitrary. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {G X : Type} [MeasurableSpace X]
variable {Ω : Type} [MeasurableSpace Ω]
variable {P Q : Model G X n p} {g : Fin m → G}
variable {f k : Cut G X m n p}
variable [MeasurableSpace G] [Fintype G] [MeasurableSingletonClass G]
variable {μ : Measure G} [IsProbabilityMeasure μ]
variable {l Δ C c e R u T W : ℝ} {J j : ℕ} {κ : ℕ → ℝ}
variable {b B : ℝ} {t : Design b B}
variable {A : G → Op n} {a : X → Spike n p} [NeZero m]

theorem estimates (s : Single μ P Q l Δ C c)
    (h : Forms P Q A a b l Δ e) (hs : ScoreRange n m J b l e κ)
    (hr : Regimes t m n p J l C c e R T W u)
    (ht : TestGuarantee t) (hk : Good k) (hk' : Bounded k) :
    Estimates (I μ P Q (restrict t R P A J κ) k) m n J Δ T κ
      (shellConst m C (decayRate b c)) (fineConst t m C c W) u := by
  have hf := good_restrict (m := m) t R P A J κ
  have hC := hr.factor
  have hc := hr.penalty
  have hq := rate_positive (zero_lt_one.trans_le hr.big) hc
  have ha := rate_aspect hr.big hc hr.aspect
  have hn {i : ℕ} {v : ℝ≥0∞} (hi : i ≤ J) (hd : spacing i ≤ Δ)
      (hb : Barrier P Q (restrict t R P A J κ (m := m)) k (fun _ => v)) :=
    negative s hf hk hb hC.le hq (spacing_pos i) (spacing_le i) ha
      (hr.negative_shell hi hd)
  constructor
  · intro hd
    have hb : Barrier P Q (restrict t R P A J κ (m := m)) k (fun _ => 1) :=
      fun g x z _ _ => both_one P Q (bounded_restrict t R P A J κ) hk' g x z
    exact (hn hr.last (spacing_one.trans_le hd.le) hb).trans (apart_bound m hC hq)
  · intro i hi hj hd hd'
    exact (hn hj hd.le (score_barrier h hr.aspect hk' hs (mem_Icc.mpr ⟨hi,hj.le⟩) hd')).trans
      (shell_bound m i (κ i) hC hq)
  · intro hd
    have hj : J ∈ Icc 1 J := mem_Icc.mpr ⟨hr.last,le_rfl⟩
    obtain ⟨hp,h0,h1,h2⟩ := fineConst_bounds t m hr.big hC hc hr.width
    by_cases hj' : quadratic l Δ C c n ≤ -(decayRate b c * exp (-T)^2)
    · have hb := score_barrier (t := t) (R := R) h hr.aspect hk' hs hj hd
      exact (negative s hf hk hb hC.le hq (exp_pos _) (exp_le_one_iff.mpr
        (neg_nonpos.mpr hr.time)) ha hj').trans
        (fine_negative m n J _ hr.time hr.cost hC hq h0)
    · obtain ⟨hu,hw,hpn,hn',hm,hB,he⟩ := hr.positive_case hj'
      have hb := test_barrier h hr.aspect ht hk' hs hj hd hu.positive hn' hm hr.align hB he
      exact (joint s hf hk (mtestBound t R n p _) hb).trans
        (fine_integral hr.aspect.hp hr.aspect.hn hC hc.le hr.time hu hw hpn hp.le h1 h2)


end GraphClustering.Replicate
end
