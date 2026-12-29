module

public import PressureOriginalPairStirling

/-! The numerator and denominator estimates in the proof of lik:hist.
The binary entropy expression uses 0 log 0 = 0 at both endpoints. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount.Original

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}
variable {a : Color → ℝ}

variable {ω₀ : ℝ}

def information (ω : ℝ) :=
  ((1+ω)*log (1+ω) + (1-ω)*log (1-ω))/2

theorem information_eq (hh : ∑ i, a i = 1) :
    avg a (fun i => log (factor (avg a spin) i)) = information (avg a spin) := by
  let ω := avg a spin
  have he (i : Color) : log (factor ω i) =
      ((1+spin i)*log (1+ω) + (1-spin i)*log (1-ω))/2 := by
    have hs := abs_spin i
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with h|h
    · rw [factor,h,mul_one]; ring
    · rw [factor,h,mul_neg_one,← sub_eq_add_neg]; ring
  change avg a (fun i => log (factor ω i)) = information ω
  simp only [avg,he,mul_div_assoc',mul_add,mul_sub,mul_one,← mul_assoc,
    ← sum_div,sum_add_distrib,← sum_mul,sum_sub_distrib,hh]
  rfl

theorem uniform_atom (hl : 0 < l) (hI : Fintype.card I = l) (g : I → Color) :
    atom (biased (avg (emp l (hist g)) spin)) l (hist g) =
      exp (l * information (avg (emp l (hist g)) spin)) * atom (biased 0) l (hist g) := by
  let ω := avg (emp l (hist g)) spin
  have hh := emp_sum hl ((hist_sum g).trans hI)
  have hp (i : I) : 0 < factor ω (g i) := by
    have hv := biased_lower hh (emp_nonneg _ _) (g i)
    have hn : 0 < hist g (g i) := by
      rw [hist_eq]
      exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨i,mem_univ i,by simp⟩
    have he : 0 < emp l (hist g) (g i) := by unfold emp; positivity
    change emp l (hist g) (g i)/2 ≤ factor ω (g i)/4 at hv
    linarith
  have hv : exp (l * information ω) = ∏ i, factor ω (g i) := by
    have he : (∑ i, log (factor ω (g i)))/(l:ℝ) = information ω :=
      (avg_emp (g := g) l (fun i => log (factor ω i))).symm.trans (information_eq hh)
    rw [← he,mul_div_cancel₀ _ (by positivity),Real.exp_sum]
    simp only [exp_log (hp _)]
  change atom (biased ω) l (hist g) = exp (l * information ω) * atom (biased 0) l (hist g)
  rw [atom,atom,← hist_prod,← hist_prod,hv,mul_left_comm (∏ i, factor ω (g i))]
  congr 1
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp [biased,factor]
  ring

theorem denominator (hl : 0 < l) (hI : Fintype.card I = l) (g : I → Color)
    (h0 : ω₀ < 1) (hb : Balanced (emp l (hist g)) (K/√l)) :
    let ω := avg (emp l (hist g)) spin
    exp (-(l:ℝ)*information ω - loss K ω₀ ω l) / (exp 1 ^ 4 * √l ^ 3) ≤
      atom (biased 0) l (hist g) := by
  intro ω
  have hn := (hist_sum g).trans hI
  have h := (mode_lower hl hn).trans (atom_bound hl hn h0 hb)
  rw [uniform_atom hl hI g,← mul_assoc,← exp_add] at h
  refine le_trans (b := (1/(exp 1 ^ 4 * √l ^ 3)) /
    exp (loss K ω₀ ω l + l * information ω)) (le_of_eq ?_) ?_
  · rw [show -(l:ℝ)*information ω - loss K ω₀ ω l =
      -(loss K ω₀ ω l + l * information ω) by ring,exp_neg]
    ring
  · rw [div_le_iff₀ (exp_pos _),mul_comm (atom _ _ _)]
    exact h

theorem core_lower (hh : ∑ i, a i = 1) (hb : Balanced a K)
    (h0 : ω₀ < 1) (hw : |avg a spin| ≤ ω₀) (hs : 4*K ≤ 1-ω₀) (i : Color) :
    (1-ω₀)/8 ≤ a i := by
  have hu := factor_range (sub_pos.mpr h0)
    (show |avg a spin| ≤ 1-(1-ω₀) by linarith) i
  have h := (abs_le.mp (diff_bound hh hb i)).1
  rw [biased] at h
  linarith [hu.1]

/-- The tilted histogram's central atom is at most a constant times L^(-3/2). -/
theorem numerator (hl : 0 < l) (hm : 2*m = l) (hI : Fintype.card I = l) (g : I → Color)
    (h0 : ω₀ < 1) (hb : Balanced (emp l (hist g)) (K/√l))
    (hw : |avg (emp l (hist g)) spin| ≤ ω₀) (hlarge : 4*K ≤ (1-ω₀)*√l)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg (emp l (hist g)) spin) z) :
    totalMass m (law τ σ (z/ρ)) (hist g) ≤
      (12/(share δ/4))^3 * (exp 1 / (√((1-ω₀)/8) ^ 4 * √l ^ 3)) := by
  have hN := (hist_sum g).trans hI
  have hh := emp_sum hl hN
  have h := law_pairs hh (emp_nonneg _ _) hd ht hs hr hr' he hc
  have hu := core_lower hh hb h0 hw (by rw [← mul_div_assoc,div_le_iff₀ (by positivity)]; exact hlarge)
  have hv := mode_upper hl hN (by linarith : 0 < (1-ω₀)/8) hu
  have hp := share_pos hd
  exact (pair_bound (by decide) hl hN h hm).trans (mul_le_mul_of_nonneg_left hv (by positivity))

/-- At arbitrary overlap, the probability of a prescribed histogram cannot exceed one. -/
theorem numerator_global (m : ℕ) (N : State Color) (hh : ∑ i, a i = 1) (ha : ∀ i, 0 ≤ a i)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1-δ) (he : τ*σ = ρ) (hc : Center ρ (avg a spin) z) :
    totalMass m (law τ σ (z/ρ)) N ≤ 1 := by
  let P := law τ σ (z/ρ)
  have h := law_pairs hh ha hd ht hs hr hr' he hc
  have hp (j) : 0 ≤ P j :=
    le_trans (mul_nonneg h.pos.le (mul_nonneg (ha _) (ha _))) (h.lower j)
  calc
    _ ≤ ∑ f : Slot m → Color, pairMass P f := by
      refine sum_le_sum fun f _ => ?_
      split
      · exact le_rfl
      · exact prod_nonneg fun _ _ => hp _
    _ = ∏ _i : Fin m, ∑ c : Color × Color, P c := by
      rw [Fintype.prod_sum (κ := fun _ => Color × Color) (fun _ => P)]
      refine Fintype.sum_equiv (unzip m Color).symm _ _ fun f => ?_
      rfl
    _ = 1 := by simp [P,h.prob]

end GraphClustering.PairCount.Original
end
