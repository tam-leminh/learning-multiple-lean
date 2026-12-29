module

public import Degree
public import ProfileInverseCoordinates
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! All the finite recovery formulas are smooth near each admissible observation. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section

namespace GraphClustering.Degree.ProfileRecovery

variable {ℓ : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ} {z : ℝ}
  {o : Obs ℓ}

private theorem smooth_product (i : Fin ℓ) (s : List (Fin ℓ)) :
    ContDiffAt ℝ 1 (fun x : Obs ℓ =>
      (s.map (fun j => x.1.2 i - x.1.2 j)).prod) o := by
  induction s with
  | nil => simp only [List.map_nil, List.prod_nil]; fun_prop
  | cons j s ih =>
    simp only [List.map_cons, List.prod_cons]
    exact ContDiffAt.mul (by fun_prop) ih

private theorem smooth_eliminate (a : Obs ℓ → ℕ → ℝ) (s : List (Fin ℓ)) (k : ℕ)
    (ha : ∀ m, k ≤ m → m ≤ k + s.length → ContDiffAt ℝ 1 (fun x => a x m) o) :
    ContDiffAt ℝ 1 (fun x => eliminate x.1 (a x) s k) o := by
  induction s generalizing k with
  | nil => exact ha k le_rfl (by simp)
  | cons j s ih =>
    simp only [List.length_cons] at ha
    simp only [eliminate]
    refine ContDiffAt.sub (ih (k+1) ?_) (ContDiffAt.mul (by fun_prop) (ih k ?_))
    · intro m hm h
      exact ha m (by omega) (by omega)
    · intro m hm h
      exact ha m hm (by omega)

private theorem smooth_mass (k : ℕ) :
    ContDiffAt ℝ 1 (fun x : Obs ℓ => mass x.1 k) o := by
  unfold mass phi
  simp only [div_eq_mul_inv]
  fun_prop

private theorem smooth_mean :
    ContDiffAt ℝ 1 (fun x : Obs ℓ => mean x.1) o := by
  unfold mean
  fun_prop

private theorem smooth_avg (hδ : 0 < δ) (hη : InBox δ R o.1)
    (d : ℕ) (v : Obs ℓ → ℕ → ℝ)
    (hv : ∀ k, d ≤ k → k < d + ℓ → ContDiffAt ℝ 1 (fun x => v x k) o) (i : Fin ℓ) :
    ContDiffAt ℝ 1 (fun x => decodeAvg x.1 d (v x) i) o := by
  have hi := i.isLt
  have hl : (otherRates i).length = ℓ - 1 := by simp [otherRates]
  unfold decodeAvg
  refine ContDiffAt.div ?_ ?_ (momentFactor_ne hδ hη i d)
  · refine smooth_eliminate (fun x k => (k.factorial : ℝ) * mass x.1 k * v x k)
      (otherRates i) d ?_
    intro m hm hm'
    exact ContDiffAt.mul (ContDiffAt.mul contDiffAt_const (smooth_mass m))
      (hv m hm (by omega))
  · unfold momentFactor rateProduct
    exact ContDiffAt.mul (by fun_prop) (smooth_product i (otherRates i))

variable [NeZero ℓ]

private theorem smooth_scaledQ (hδ : 0 < δ) (hη : InBox δ R o.1) (i : Fin ℓ) :
    ContDiffAt ℝ 1 (fun x => scaledQ x i) o := by
  refine smooth_avg hδ hη 0 vertexAvg ?_ i
  intro k _ hk
  simp only [vertexAvg, dite_eq_left (show k < ℓ by omega)]
  exact ContDiffAt.div (by fun_prop) ((smooth_mass k).sqrt (mass_pos hδ hη k).ne')
    (Real.sqrt_pos.mpr (mass_pos hδ hη k)).ne'

private theorem smooth_scale (hδ : 0 < δ) (hη : InBox δ R o.1) :
    ContDiffAt ℝ 1 scale o := by
  unfold scale
  exact ContDiffAt.sum (fun i _ => ContDiffAt.mul (by fun_prop) (smooth_scaledQ hδ hη i))

private theorem smooth_signal (hδ : 0 < δ) (hη : InBox δ R o.1)
    (hne : o.2.2.2.1 ≠ 0) : ContDiffAt ℝ 1 signal o := by
  have hc : ContDiffAt ℝ 1 (fun x : Obs ℓ => cg x.1) o :=
    ContDiffAt.div (by fun_prop) smooth_mean (mean_pos hδ hη).ne'
  unfold signal
  exact ContDiffAt.div (by fun_prop)
    (ContDiffAt.mul (hc.sqrt (cg_pos hδ hη).ne') (by fun_prop))
    (mul_ne_zero (Real.sqrt_pos.mpr (cg_pos hδ hη)).ne' hne)

private theorem smooth_path (hδ : 0 < δ) (hη : InBox δ R o.1)
    (hne : o.2.2.2.1 ≠ 0) (ht : signal o ≠ 0) (hz : scale o ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) (hk' : k < 1 + ℓ) :
    ContDiffAt ℝ 1 (fun x => pathRatio x k) o := by
  have hs : ContDiffAt ℝ 1 (fun x : Obs ℓ => sizeMass x.1 k) o :=
    ContDiffAt.div (ContDiffAt.mul contDiffAt_const (smooth_mass k)) smooth_mean
      (mean_pos hδ hη).ne'
  simp only [pathRatio, dite_eq_left (show k - 1 < ℓ by omega)]
  exact ContDiffAt.div (by fun_prop)
    ((((smooth_mean.sqrt (mean_pos hδ hη).ne').mul
      (smooth_signal hδ hη hne)).mul hs).mul (smooth_scale hδ hη))
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (mean_pos hδ hη)).ne'
      ht) (size_pos hδ hη hk).ne') hz)

theorem smooth_decode (hδ : 0 < δ) (hη : InBox δ R η)
    (he : Admissible η τ B e) (ht : e.2.2 ≠ 0) (hz : 0 < z) :
    ContDiffAt ℝ 1 decode (encode (η,e,z)) := by
  let o := encode (η,e,z)
  have hbox : InBox δ R o.1 := hη
  have hne := edge_ne hδ hη he ht hz
  have hz' : scale o ≠ 0 := by
    rw [show scale o = 1 / z from scale_encode hδ hη he z]
    positivity
  have ht' : signal o ≠ 0 := by
    rw [show signal o = e.2.2 from signal_encode hδ hη he ht hz]
    exact ht
  unfold decode
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_)
    (ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) (smooth_signal hδ hbox hne))
  · exact (smooth_scaledQ hδ hbox i).div (smooth_scale hδ hbox) hz'
  · refine smooth_avg hδ hbox 1 (fun x k => Real.sqrt (pathRatio x k)) ?_ i
    intro k hk hk'
    refine (smooth_path hδ hbox hne ht' hz' hk hk').sqrt ?_
    change pathRatio (encode (η,e,z)) k ≠ 0
    rw [pathRatio_encode hδ hη he ht hz hk hk']
    exact pow_ne_zero _ (r_pos hδ hη he k).ne'

end GraphClustering.Degree.ProfileRecovery
end
