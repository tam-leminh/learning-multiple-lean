module

public import ReplicatePair

/-! The joint test bound as a measurable function of the largest absolute cosine. -/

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
variable {b B R : ℝ} {t : Design b B} {A A' : G → Op n}
variable {j J : ℕ} {κ : ℕ → ℝ} {x z : Fin m → X}
variable {l Δ e C C₀ : ℝ} {a : X → Spike n p}
variable [NeZero m]

def peak (y : Fin m → ℝ) := univ.sup' univ_nonempty y

theorem peak_attained (y : Fin m → ℝ) : ∃ i, peak y = y i := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty y
  exact ⟨i,hi⟩

theorem le_peak (y : Fin m → ℝ) (i : Fin m) : y i ≤ peak y := le_sup' y (mem_univ i)

theorem peak_le {y : Fin m → ℝ} {r : ℝ} : peak y ≤ r ↔ ∀ i, y i ≤ r := by
  simp [peak,sup'_le_iff]

theorem mpeak : Measurable (peak (m := m)) := by
  have h := Finset.measurable_sup' (s := (univ : Finset (Fin m))) univ_nonempty
    (f := fun i (y : Fin m → ℝ) => y i) (fun i _ => measurable_pi_apply i)
  have he : peak (m := m) = univ.sup' univ_nonempty
      (fun i (y : Fin m → ℝ) => y i) :=
    funext fun y => (Finset.sup'_apply univ_nonempty
      (fun i (x : Fin m → ℝ) => x i) y).symm
  rw [he]
  exact h

def maxCos (p : ℕ) (y : Fin m → ℝ) := peak y / √p

def testBound (t : Design b B) (R : ℝ) (n p : ℕ) (u : ℝ≥0∞) (y : Fin m → ℝ) :=
  if maxCos p y ≤ R then u
  else if maxCos p y ≤ top t then t.total n (maxCos p y / 2)
  else 1

theorem mtestBound (t : Design b B) (R : ℝ) (n p : ℕ) (u : ℝ≥0∞) :
    Measurable (testBound t R n p u (m := m)) := by
  have hm : Measurable (maxCos (m := m) p) := mpeak.div_const _
  exact Measurable.ite (measurableSet_le hm measurable_const) measurable_const
    (Measurable.ite (measurableSet_le hm measurable_const)
      (measurable_const.mul (mex (measurable_const.mul ((hm.div_const _).pow_const 3))))
      measurable_const)

theorem max_angle (h : Forms P Q A a b l Δ e) (hp : 0 < p)
    (x z : Fin m → X) :
    ∃ i, |⟪(a (z i)).t,direction (P.w (x i))⟫| = maxCos p (angles P Q x z) := by
  obtain ⟨i,hi⟩ := peak_attained (angles P Q x z)
  refine ⟨i,?_⟩
  rw [maxCos,hi,h.aligned,real_inner_comm,dir_pair,angles,scaled,
    mul_div_cancel_left₀ _ (by positivity)]

theorem test_barrier (h : Forms P Q A a b l Δ e) (hs : Side n p b)
    (ht : TestGuarantee t) (hk : Bounded k) (hr : ScoreRange n m J b l e κ)
    (hj : J ∈ Icc 1 J) (hΔ : Δ ≤ spacing J)
    (hR : 0 < R) (hn : 1 ≤ n*R) (hmin : (n:ℝ)^(-(1/3:ℝ)) ≤ R)
    (hB : 0 ≤ B) (hB' : B*R ≤ 1) (he : e+|1-l|+Δ^2 ≤ B*R) :
    Barrier P Q (restrict t R P A J κ) k (testBound t R n p (cost m J (κ J))) := by
  intro g x z hx hz
  unfold testBound
  split
  · exact score_barrier h hs hk hr hj hΔ g x z hx hz
  next h1 =>
    split
    next h2 =>
      obtain ⟨i,hi⟩ := max_angle h hs.hp x z
      have hd := (rate_error h.level hr.high (h.rate _ _ (hz i))).trans he
      refine (both_clear hk).trans ?_
      rw [h.means_eq]
      exact clear_miss ht hs hmin hn hR (A := A ∘ g) (w := P.w ∘ x) i
        (h.dir _ _ (hx i)) (a := a ∘ z) (h.regular _ _ (hz i)) hB (hd.trans hB') hd hi
        (le_of_not_ge h1) h2
    · exact both_one P Q (bounded_restrict t R P A J κ) hk g x z


end GraphClustering.Replicate
end
