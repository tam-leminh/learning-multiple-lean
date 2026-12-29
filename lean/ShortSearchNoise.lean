module

public import ShortSearchHorizon

/-! Simultaneous risk over the short lists. The threshold in n is independent
of the directions, candidate matrices and prescribed far-score mean bound. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory
open scoped Classical Topology ENNReal NNReal RealInnerProductSpace ProbabilityTheory
namespace GraphClustering.ShortSearch

open GraphClustering.Cycle Replicate ShortGaussian

variable {m d n l p : ℕ} {B C K : ℝ}

theorem combine {T s r b E F : ℝ} (hT : 0 < T) (hs : 0 < s)
    (hr : 0 ≤ r) (h : T ≤ r*s) (hb : 0 ≤ b) (hE : 0 ≤ E) (hF : 0 ≤ F) :
    E * (1 / √T) + F * (1+b) / √s ≤ (E + F*√r) * (1+b) / √T := by
  have hle := sqrt_le_sqrt h
  rw [sqrt_mul hr] at hle
  rw [add_mul, add_div]
  refine add_le_add ?_ ?_
  · rw [← mul_div_assoc]
    gcongr
    linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ F*(1+b))).trans_eq ?_
  ring

theorem finite_search (hm : 0 < m) (hd : m = 2*d) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop, ∀ {p : ℕ} [NeZero p] {I : Type} [Fintype I]
      (A : I → Fin m → ScaleData n p) (v : I → ℕ) (w : Steps (stop d n) → I),
      (∀ i, v i ∈ Icc 1 (stop d n)) →
      (∀ j ∈ Icc 1 (stop d n), ((univ.filter fun i => v i = j).card:ℝ) ≤ B*((2:ℝ)^j)^d) →
      (∀ j, v (w j) = j.val) →
      (∀ j, cycleTime m j.val - C ≤ mean A v (w j)) →
      (∀ i j r, 0 ≤ Path.innerTrace (A i r).H (A j r).H) →
      Diag.Aspect (Fin n) (Fin p) K →
      (∀ x, Diag.Hyp (4^stop d n) K (log n) (coord A v x)) →
      ∀ b : ℝ, 0 ≤ b → (ScaleData.law m n p).real (mistake A v w b) ≤
        D * (1+b) / √(clock 1 n) := by
  obtain ⟨R,hR,hp⟩ := path_bound hm
  have hu := threshold_pos hm
  have hE := (Coupling.coefficient_pos hK hu).le
  have hF := riskFactor_nonneg m hR hC hB
  have hf := divisor_pos d
  refine ⟨Coupling.coefficient K (threshold m) + riskFactor m R C B * √(divisor d),
    by positivity,?_⟩
  filter_upwards [lemma22_uniform hK zero_lt_one (error_limit d),stop_eventually d,
    size_eventually m d hB,error_bound d,rate_eventually,log_inf.eventually (eventually_ge_atTop 2),
    eventually_gt_atTop 0] with n hs ht hsize he hrate hlog hn
  intro p _ I _ A v w hv hc hw hnear hpos haspect hcoord b hb
  let _ : NeZero n := ⟨hn.ne'⟩
  have hj := hs (by linarith) (coord A v) Prod.snd haspect hcoord
  have hT := zero_lt_one.trans_le ht.1
  have hl : 0 < (stop d n:ℝ) := by exact_mod_cast ht.2.1
  have hr := Coupling.cost_rate hK hu hT.le (Nat.cast_nonneg _) (hsize v hv hc)
    (by unfold cycleError; positivity) he
  refine (mistake_bound hm hd ht.2.1 hC hB hR hp hv hc hw hnear hpos hj hlog
    (exp_pos _ : 0 < Coupling.width (clock 1 n)) hb).trans ?_
  refine (add_le_add (hr.trans (mul_le_mul_of_nonneg_left hrate hE)) le_rfl).trans ?_
  exact combine hT hl hf.le ht.2.2.2 hb hE hF

end GraphClustering.ShortSearch
end
