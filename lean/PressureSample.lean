module

public import PressureSize

/-! A single empirical restriction involving four statistics per observed degree. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.PairCount
open scoped Topology Classical
namespace GraphClustering.Pressure

variable {k : ℕ} {x y ρ b c A : ℝ}
open MeasureTheory GraphClustering.Degree
variable {ℓ : ℕ} {η : Param ℓ} {e e' : Triple ℓ} {δ R τ B M γ : ℝ}
variable {μ ν : ℕ → Measure ℝ}
variable {n : ℕ} {d : Fin n → ℕ} {v : Fin n → ℝ} {p : ℕ → ℝ} {ε : ℝ}


def slice (d : Fin n → ℕ) (w : Fin n → ℝ) (k : ℕ) :=
  ∑ i, if d i = k then w i else 0

def Close (d : Fin n → ℕ) (w : Fin n → ℝ) (p : ℕ → ℝ) (ε : ℝ) :=
  ∀ s : Finset ℕ, ∑ k ∈ s, scale k * |slice d w k - n*p k| ≤ ε

theorem Close.apply (h : Close d v p ε) {f : ℕ → ℝ}
    (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M*scale k)
    {a : ℝ} (hp : HasSum (fun k => p k * f k) a) :
    ∑ i, v i * f (d i) - n*a ≤ M*ε := by
  have ht : HasSum (fun k => slice d v k * f k) (∑ i, v i * f (d i)) := by
    refine (hasSum_sum (s := univ) fun i _ => hasSum_ite_eq' (d i) (v i*f (d i))).congr_fun ?_
    intro k
    rw [slice,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    by_cases he : d i = k <;> simp [he]
  apply hasSum_le_of_sum_le (ht.sub (hp.mul_left (n:ℝ)))
  intro s
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h s) hM)
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [← mul_assoc (n:ℝ),← sub_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hf k) (abs_nonneg _)

theorem Close.zero (h : Close d v (fun _ => 0) ε) {f : ℕ → ℝ}
    (hM : 0 ≤ M) (hf : ∀ k, |f k| ≤ M*scale k) :
    ∑ i, v i * f (d i) ≤ M*ε := by
  simpa only [mul_zero,sub_zero] using h.apply hM hf (a := 0) (by simp)

structure Good (η : Param ℓ) (μ : ℕ → Measure ℝ)
    (d : Fin n → ℕ) (v : Fin n → ℝ) (ε : ℝ) : Prop where
  support : ∀ i, v i ∈ Set.Icc (0:ℝ) (√2)
  count : Close d (fun _ => 1) (mass η) ε
  l : Close d (fun i => v i-first (μ (d i))) (fun _ => 0) ε
  q : Close d (fun i => v i^2-second (μ (d i))) (fun _ => 0) ε
  w : Close d (fun i => v i^4-fourth (μ (d i))) (fun _ => 0) ε

theorem Good.error (hg : Good η μ d v ε) {a : ℕ → Coeff} (hM : 0 ≤ M)
    (ha : ∀ k, (a k).bounded (M*scale k)) :
    ∑ i, (a (d i)).error (μ (d i)) (v i) ≤ 3*M*ε := by
  have h₁ := hg.l.zero (f := fun k => (a k).l) hM (fun k => (ha k).1)
  have h₂ := hg.q.zero (f := fun k => (a k).q) hM (fun k => (ha k).2.1)
  have h₃ := hg.w.zero (f := fun k => (a k).w) hM (fun k => (ha k).2.2)
  simp only [Coeff.error,sum_add_distrib,mul_comm (a _).l,mul_comm (a _).q,mul_comm (a _).w]
  linarith only [h₁,h₂,h₃]

theorem Good.square [NeZero ℓ] (hg : Good η μ d v ε) (h : Laws η e μ)
    (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e) :
    ∑ i, v i^2 ≤ (n:ℝ) + 3*ε := by
  have h₁ := hg.q.zero (f := fun _ => 1) (M := 1) zero_le_one
    (fun k => by simpa using (scale_ge k).1)
  have hh (k : ℕ) : |Degree.avg η e.1 k| ≤ 2*scale k := by
    have := h.prob k
    obtain ⟨h₁,h₂⟩ := second_bounds (h.bounds k)
    rw [← h.q,abs_of_nonneg h₁]
    linarith [(scale_ge k).1]
  have h₂ := hg.count.apply (by norm_num) hh (q_sum hδ hη he)
  simp only [mul_one,one_mul,h.q,sum_sub_distrib] at h₁ h₂
  linarith

theorem envelope_pos (hr : 0 < ρ) (hA : 0 < A) : 0 < envelope ρ A := by
  unfold envelope
  positivity

theorem sample_pressure [NeZero ℓ] (hg : Good η μ d v ε)
    (h : Laws η e μ) (h' : Laws η e' ν) (hp : LoadingPair μ ν b γ)
    (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e)
    (he' : Admissible η τ B e') (hr : 0 < ρ) (hr' : ρ ≤ 1)
    (hc : cg η*ρ < 1) (hj : 0 < endpointProduct η e e')
    (ht : e.2.2*e'.2.2 = ρ) (hs : A = slope η e e' ρ)
    (hx : 0 ≤ x) (hx' : x ≤ ρ) (hb : 0 ≤ b) :
    ∑ i, exponent ν ρ x b (d i) (v i) ≤
      n * (rawProduct η e e'*b^2/2 - loss η e e' A*(b-A*x)^2)
        + (envelope ρ A+30)*ε*(x^2+b^2) := by
  have hA : 0 < A := hs.symm ▸ slope_pos hr hc hj
  choose a ha hv using exponent_bound h h' hp hr hr' hA hx hx' hb
  have hu := sum_le_sum (s := univ) fun i _ => hv (d i) (v i) (hg.support i)
  rw [sum_add_distrib] at hu
  have hw := hg.error (by positivity) ha
  have h₁ := envelope_pos hr hA
  have h₂ := hg.count.apply (by positivity) (fun k => major_bound h h' hp hr hA hb k x)
    (major_sum hδ hη he he' hr hc hj ht hs x b γ)
  simp only [one_mul] at h₂
  linarith only [hu,hw,h₂]

end GraphClustering.Pressure
end
