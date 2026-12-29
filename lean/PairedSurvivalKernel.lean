module

public import PairedSurvivalReady
public import ReplicatePair

/-! Connect simultaneous translated scores to the conditional kernel
for two restricted likelihoods. Each restriction subtracts its own signal,
so the other signal appears in its score. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.Replicate.Paired

open Real MeasureTheory ProbabilityTheory GraphClustering.Probe GraphClustering.Angular
  GraphClustering.Cycle GraphClustering.Cycle.Multi GraphClustering.GaussianPath
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical ProbabilityTheory

variable {m n p J j M : ℕ} {A : Bool → Fin m → Op n} {x : Bool → Fin m → Spike n p}
  {B C d a b L K T : ℝ}


variable {G X : Type} [MeasurableSpace X] {P Q : Model G X n p}
    {U V : G → Op n} {f g : X → Spike n p} {B' R Δ e : ℝ}
    {t : Design B B'} {o : Fin m → G} {v w : Fin m → X}

def sides (U V : G → Op n) (o : Fin m → G) (s : Bool) : Fin m → Op n :=
  if s then U ∘ o else V ∘ o

def shifts (f g : X → Spike n p) (v w : Fin m → X) (s : Bool) : Fin m → Spike n p :=
  if s then f ∘ w else g ∘ v

theorem conditional_le (h₁ : Forms P Q U f B 1 Δ e)
    (h₂ : Forms Q P V g B 1 Δ e) (t : Design B B') (R : ℝ) (J : ℕ) (b a : ℝ)
    (o : Fin m → G) (v w : Fin m → X) :
    both P Q (restrict t R P U J (cutoff b a)) (restrict t R Q V J (cutoff b a)) o v w ≤
      standard m n p (passes (sides U V o) (shifts f g v w) J b a) := by
  rw [← lintegral_indicator_one (passes_meas _ _ _ _ _)]
  apply lintegral_mono
  intro Z
  by_cases h : Pass t R P U J (cutoff b a) o v (Z + means Q w)
  · by_cases h' : Pass t R Q V J (cutoff b a) o w (Z + means P v)
    · have hz : Z ∈ passes (sides U V o) (shifts f g v w) J b a := by
        rw [h₁.means_eq] at h
        rw [h₂.means_eq] at h'
        intro u
        cases u
        · exact h'.2
        · exact h.2
      simp [restrict,h,h',hz]
    simp [restrict,h']
  simp [restrict,h]

theorem form_rates {z : ℝ} (he : |z - √1 * (1-Δ^2/2)| ≤ e)
    (hΔ : 0 ≤ Δ) (hsmall : Δ^2/2 + e ≤ 1)
    (hi : 1 ≤ j → Δ ≤ spacing j) (ht : (4:ℝ)^j * e ≤ 1) :
    0 ≤ z ∧ |z| ≤ 1+e ∧ (4:ℝ)^j * |z-1| ≤ 2 := by
  have he' := he
  rw [sqrt_one,one_mul,abs_le] at he'
  have hz : 0 ≤ z := by linarith only [he',hsmall]
  have hz' : |z| ≤ 1+e := by
    rw [abs_of_nonneg hz]
    linarith only [he',sq_nonneg Δ]
  refine ⟨hz,hz',?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [pow_zero,one_mul] at ht ⊢
    rw [abs_of_nonneg hz] at hz'
    rw [abs_le]
    constructor <;> linarith only [hz,hz',ht]
  exact (tight_rate zero_le_one (by norm_num) hΔ he hj (hi hj) (by simpa using ht)).1

/-- The trace hypothesis need only hold where both draws were retained. -/
def TraceGap (P Q : Model G X n p) (U V : G → Op n) (j : ℕ) (d : ℝ) :=
  ∀ o v w, P.a o v ≠ 0 → Q.a o w ≠ 0 →
    0 ≤ Path.innerTrace (entries (U o)) (entries (V o)) ∧
    d ≤ (4:ℝ)^j * (1-Path.innerTrace (entries (U o)) (entries (V o)))

theorem Ready.barrier (hk : Ready m n B C d m T K)
    (h₁ : Forms P Q U f B 1 Δ e) (h₂ : Forms Q P V g B 1 Δ e)
    (hs : Side n p B) (hgap : TraceGap P Q U V j d)
    (hsmall : Δ^2/2 + e ≤ 1) (hi : 1 ≤ j → Δ ≤ spacing j)
    (ht : (4:ℝ)^j * e ≤ 1) (he : e ≤ C*log n*(n:ℝ)^(-1/3:ℝ))
    (hj : (j:ℝ) ≤ T^(1/8:ℝ)) (hb : 0 ≤ b) (ha : 0 ≤ a) (t : Design B B') (R : ℝ) :
    Barrier (m := m) P Q (restrict t R P U (boundaryHorizon T) (cutoff b a))
      (restrict t R Q V (boundaryHorizon T) (cutoff b a))
      (fun _ => ENNReal.ofReal (price m j K T b a)) := by
  intro o v w hv hw
  let A := sides U V o
  let x := shifts f g v w
  have hr (s r) : Regular B (A s r) (x s r) := by
    cases s
    · exact h₂.regular _ _ (hv r)
    · exact h₁.regular _ _ (hw r)
  have hrate (s r) : |(x s r).rate (A s r) - √1 * (1-Δ^2/2)| ≤ e := by
    cases s
    · exact h₂.rate _ _ (hv r)
    · exact h₁.rate _ _ (hw r)
  have hbounds (s r) := form_rates (hrate s r) h₁.distance hsmall hi ht
  have hlevel (s r) : |(x s r).rate (A s r)| ≤ 1 + C*log n*(n:ℝ)^(-1/3:ℝ) :=
    (hbounds s r).2.1.trans (add_le_add le_rfl he)
  have hsep : Separated A j d := fun r => hgap _ _ _ (hv r) (hw r)
  have hmean : MeanLower A x j (boundaryHorizon T) m :=
    mean_lower (fun s r => (hbounds s r).1) (fun s r => (hbounds s r).2.2)
  exact (conditional_le h₁ h₂ t R _ b a o v w).trans (hk hs hb ha hj hr hlevel hsep hmean)

end GraphClustering.Replicate.Paired
end
