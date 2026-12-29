module

public import ReferenceWeights

/-! Conditioning the independent mixed Poisson degrees on even sum. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}


def productMass (η : Param ℓ) (d : Fin n → ℕ) := ∏ i, mass η (d i)

theorem productMass_pos [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (d : Fin n → ℕ) :
    0 < productMass η d := prod_pos fun _ _ => mass_pos hδ hη _

theorem productMass_one [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (n : ℕ) :
    ∑' d : Fin n → ℕ, ENNReal.ofReal (productMass η d) = 1 := by
  induction n with
  | zero => simp [productMass,tsum_fintype]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => ℕ)).tsum_eq]
    have he (p : ℕ × (Fin n → ℕ)) :
        productMass η ((Fin.consEquiv (fun _ : Fin (n+1) => ℕ)) p) =
          mass η p.1 * productMass η p.2 := by
      rw [productMass,Fin.prod_univ_succ]
      simp [Fin.consEquiv,productMass]
    simp_rw [he,ENNReal.ofReal_mul (mass_pos hδ hη _).le]
    rw [tsum_prod (f := fun k (d : Fin n → ℕ) => ENNReal.ofReal (mass η k) *
      ENNReal.ofReal (productMass η d))]
    simp_rw [ENNReal.tsum_mul_left,ih,mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (mass_pos hδ hη _).le)
      (mass_hasSum hη).summable,(mass_hasSum hη).tsum_eq,ENNReal.ofReal_one]

def evenMass (η : Param ℓ) (d : Fin n → ℕ) :=
  if Even (size d) then ENNReal.ofReal (productMass η d) else 0

def normalizer (η : Param ℓ) (n : ℕ) := ∑' d : Fin n → ℕ, evenMass η d

theorem normalizer_bounds [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (n : ℕ) :
    0 < normalizer η n ∧ normalizer η n ≤ 1 := by
  constructor
  · refine lt_of_lt_of_le ?_ (le_tsum (evenMass η) (fun _ : Fin n => 0))
    rw [evenMass,ite_eq_left (by simp [size])]
    exact ENNReal.ofReal_pos.mpr (productMass_pos hδ hη _)
  · refine le_trans ?_ (productMass_one hδ hη n).le
    apply tsum_le_tsum
    intro d
    simp only [evenMass]
    split <;> simp

def dProb (η : Param ℓ) (d : Fin n → ℕ) := (evenMass η d / normalizer η n).toReal

theorem dProb_nonneg (η : Param ℓ) (d : Fin n → ℕ) : 0 ≤ dProb η d := ENNReal.toReal_nonneg

theorem dProb_sum [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (n : ℕ) :
    ∑' d : Fin n → ℕ, ENNReal.ofReal (dProb η d) = 1 := by
  obtain ⟨h,h'⟩ := normalizer_bounds hδ hη n
  have hf (d : Fin n → ℕ) : evenMass η d / normalizer η n ≠ ⊤ := by
    exact ENNReal.div_ne_top (by unfold evenMass; split <;> simp) h.ne'
  simp_rw [dProb,ENNReal.ofReal_toReal (hf _),div_eq_mul_inv,ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h.ne' (h'.trans_lt ENNReal.one_lt_top).ne

theorem dProb_eq [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (he : Even (size d)) :
    dProb η d * (normalizer η n).toReal = productMass η d := by
  obtain ⟨h,h'⟩ := normalizer_bounds hδ hη n
  rw [dProb,← ENNReal.toReal_mul,ENNReal.div_mul_cancel h.ne' (h'.trans_lt ENNReal.one_lt_top).ne,
    evenMass,ite_eq_left he,ENNReal.toReal_ofReal (productMass_pos hδ hη d).le]

theorem degree_even (hg : Path.Upper g) : Even (size (degree g)) := by
  rw [← degree_order hg]
  exact even_two_mul _

def pairs (d : Fin n → ℕ) := size d / 2

theorem pairs_eq (he : Even (size d)) : 2*pairs d = size d :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp he)

theorem pairs_degree (hg : Path.Upper g) : pairs (degree g) = count g := by
  rw [pairs,← degree_order hg,Nat.mul_div_cancel_left _ (by decide)]

def graphProb (η : Param ℓ) (g : Graph n) :=
  dProb η (degree g) * simpleAvg (pairs (degree g)) (degree g) g

theorem graphProb_nonneg (η : Param ℓ) (g : Graph n) : 0 ≤ graphProb η g :=
  mul_nonneg (dProb_nonneg _ _) (simpleAvg_nonneg _ _ _)

end GraphClustering.Reference
end
