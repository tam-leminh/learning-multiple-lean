module

public import Degree
public import ProfileInverse

/-! Lemma 19. A finite set of coordinates recovers all the atom means and t.
The auxiliary positive divisor z allows a separate compactness argument. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree.ProfileRecovery

open Finset

abbrev Obs (ℓ : ℕ) := Param ℓ × (Fin ℓ → ℝ) × (Fin ℓ → ℝ) × ℝ × ℝ
abbrev Source (ℓ : ℕ) := Param ℓ × Triple ℓ × ℝ

variable {ℓ : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ} {z : ℝ}

/-- Degrees 0,...,ℓ−1 for vertices, degrees 1,...,ℓ for diagonal edges,
and both length-one and length-two paths with endpoints of degree one. -/
def observe (η : Param ℓ) (f : Coord → ℝ) : Obs ℓ :=
  (η, fun i => f (.inl i.val), fun i => f (.inr (0,i.val+1,i.val+1)),
    f (.inr (0,1,1)), f (.inr (1,1,1)))

def encode (x : Source ℓ) : Obs ℓ :=
  observe x.1 (fun i => raw x.1 x.2.1 i / x.2.2)

def vertexAvg (o : Obs ℓ) (k : ℕ) : ℝ :=
  if h : k < ℓ then o.2.1 ⟨k,h⟩ / Real.sqrt (mass o.1 k) else 0

def scaledQ (o : Obs ℓ) (i : Fin ℓ) : ℝ := decodeAvg o.1 0 (vertexAvg o) i

def scale (o : Obs ℓ) : ℝ := ∑ i, o.1.1 i * scaledQ o i

def signal (o : Obs ℓ) : ℝ := o.2.2.2.2 / (Real.sqrt (cg o.1) * o.2.2.2.1)

def pathRatio (o : Obs ℓ) (k : ℕ) : ℝ :=
  if h : k - 1 < ℓ then o.2.2.1 ⟨k-1,h⟩ /
    (Real.sqrt (mean o.1) * signal o * sizeMass o.1 k * scale o) else 0

def decode (o : Obs ℓ) : Triple ℓ :=
  (fun i => scaledQ o i / scale o,
    decodeAvg o.1 1 (fun k => Real.sqrt (pathRatio o k)), signal o)

variable [NeZero ℓ]

theorem scaledQ_encode (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ) (z : ℝ)
    (i : Fin ℓ) : scaledQ (encode (η,e,z)) i = e.1 i / z := by
  refine decodeAvg_eq hδ hη 0 (fun i => e.1 i / z) _ ?_ i
  intro k _ hk
  have hk' : k < ℓ := by omega
  have hm := Real.sqrt_pos.mpr (mass_pos hδ hη k)
  simp only [vertexAvg, dite_eq_left hk', encode, observe, raw]
  rw [show avg η (fun i => e.1 i / z) k = avg η e.1 k / z by
    simp only [avg, div_eq_mul_inv, ← mul_assoc, ← sum_mul]]
  rw [div_right_comm, mul_div_cancel_left₀ _ hm.ne']

/-- The simplex constraint replaces the infinite sum in the paper's
normalization formula, since decoding the scaled q's is linear. -/
theorem scale_encode (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (z : ℝ) : scale (encode (η,e,z)) = 1 / z := by
  unfold scale
  simp only [scaledQ_encode hδ hη]
  change ∑ i, η.1 i * (e.1 i / z) = _
  simp only [div_eq_mul_inv, ← mul_assoc, ← sum_mul, he.total]

theorem r_pos (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (k : ℕ) : 0 < avg η e.2.1 k := by
  have hr : ∃ i, 0 < e.2.1 i := by
    by_contra! hn
    have hsum : ∑ i, η.1 i * e.2.1 i ≤ 0 :=
      sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos
        (hδ.le.trans (hη.weight i)) (hn i)
    linarith [he.avg_min]
  obtain ⟨i, hi⟩ := hr
  exact sum_pos' (fun j _ => mul_nonneg (posterior_pos hδ hη k j).le (he.r_nonneg j))
    ⟨i, mem_univ _, mul_pos (posterior_pos hδ hη k i) hi⟩

theorem size_pos (hδ : 0 < δ) (hη : InBox δ R η) {k : ℕ} (hk : 0 < k) :
    0 < sizeMass η k :=
  div_pos (mul_pos (by positivity) (mass_pos hδ hη k)) (mean_pos hδ hη)

theorem edge_diag (hδ : 0 < δ) (hη : InBox δ R η) (e : Triple ℓ)
    {k : ℕ} (hk : 0 < k) :
    raw η e (.inr (0,k,k)) =
      Real.sqrt (mean η) * e.2.2 * sizeMass η k * (avg η e.2.1 k) ^ 2 := by
  rw [raw, pow_zero, mul_one, Real.sqrt_mul_self (size_pos hδ hη hk).le]
  ring

theorem edge_ne (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (ht : e.2.2 ≠ 0) (hz : 0 < z) :
    (encode (η,e,z)).2.2.2.1 ≠ 0 := by
  change raw η e (.inr (0,1,1)) / z ≠ 0
  rw [edge_diag hδ hη _ Nat.one_pos]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (Real.sqrt_pos.mpr (mean_pos hδ hη)).ne' ht) (size_pos hδ hη Nat.one_pos).ne')
    (pow_ne_zero _ (r_pos hδ hη he 1).ne')) hz.ne'

theorem signal_encode (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (ht : e.2.2 ≠ 0) (hz : 0 < z) :
    signal (encode (η,e,z)) = e.2.2 := by
  apply (div_eq_iff (mul_ne_zero (Real.sqrt_pos.mpr (cg_pos hδ hη)).ne'
    (edge_ne hδ hη he ht hz))).mpr
  change raw η e (.inr (1,1,1)) / z =
    e.2.2 * (Real.sqrt (cg η) * (raw η e (.inr (0,1,1)) / z))
  rw [raw, raw, pow_one, Real.sqrt_mul (mean_pos hδ hη).le, pow_zero, mul_one]
  ring

theorem pathRatio_encode (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (ht : e.2.2 ≠ 0) (hz : 0 < z)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k < 1 + ℓ) :
    pathRatio (encode (η,e,z)) k = (avg η e.2.1 k) ^ 2 := by
  have hm := (Real.sqrt_pos.mpr (mean_pos hδ hη)).ne'
  have hs := (size_pos hδ hη hk).ne'
  rw [pathRatio, dite_eq_left (show k - 1 < ℓ by omega), signal_encode hδ hη he ht hz,
    scale_encode hδ hη he]
  change raw η e (.inr (0,k-1+1,k-1+1)) / z /
    (Real.sqrt (mean η) * e.2.2 * sizeMass η k * (1/z)) = _
  rw [Nat.sub_add_cancel hk, edge_diag hδ hη _ hk]
  field_simp

theorem decode_encode (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (ht : e.2.2 ≠ 0) (hz : 0 < z) :
    decode (encode (η,e,z)) = e := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
    (signal_encode hδ hη he ht hz))
  · change scaledQ (encode (η,e,z)) i / scale (encode (η,e,z)) = _
    rw [scaledQ_encode hδ hη, scale_encode hδ hη he]
    field_simp
  · refine decodeAvg_eq hδ hη 1 e.2.1 _ ?_ i
    intro k hk hk'
    rw [pathRatio_encode hδ hη he ht hz hk hk', Real.sqrt_sq (r_pos hδ hη he k).le]

theorem decode_profile (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (ht : e.2.2 ≠ 0) (hz : 0 < rawNorm η e) :
    decode (observe η (profile η e)) = e := decode_encode hδ hη he ht hz

end GraphClustering.Degree.ProfileRecovery
end
