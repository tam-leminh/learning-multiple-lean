module

public import PathColorCircuitBits

/-! Appendix N, Step 7. Operation bounds for a fixed length with supplied
one-hot inputs and for all lengths using n binary trials per color. -/

@[expose] public section
noncomputable section
open Finset GraphClustering.Cycle.Compute
open scoped Classical
namespace GraphClustering.Path.Color

variable {n j L R T : ℕ} {Ω : Type} {S : Set (Ω → ℝ)}


theorem estimateCost_onehot (hj : j+1 ≤ n) :
    estimateCost n j 0 ≤ 7 * n^3 * (j+1) * 2^(j+1) := by
  have hs : (j+1)*(0+2) + j*(n*2+(j+1)*(0+2)) ≤ 6*n*(j+1) := by
    calc
      _ ≤ n*2 + j*(n*2+n*2) := by gcongr
      _ ≤ _ := by nlinarith
  have hn : 0 < n := by omega
  have he : n^2 ≤ n^3*(j+1)*2^(j+1) :=
    (Nat.pow_le_pow_right hn (by decide : 2 ≤ 3)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (by positivity)))
  calc
    _ ≤ 2^(j+1) * n^2 * (6*n*(j+1)) + n^3*(j+1)*2^(j+1) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hs) he
    _ = _ := by ring

theorem trialCost_le (hL : L+1 ≤ n) : trialCost L n ≤ 8*n^3 := by
  have h : L * 2 + (L+1) * (L*2+1) + 2 ≤ 8*n^2 := by
    calc
      _ ≤ n*2 + n*(n*2+1) + 2 := by gcongr <;> omega
      _ ≤ _ := by nlinarith
  exact (Nat.mul_le_mul_left n h).trans_eq (by ring)

variable {a b K : ℕ}

theorem estimateCost_le (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) (hb : b ≤ 8*n^3) :
    estimateCost n L b ≤ 23*n^(a+7) := by
  have hn : 0 < n := by omega
  have hw : (L+1)*(b+2) ≤ 10*n^4 := by
    have he : b+2 ≤ 10*n^3 := by have := Nat.one_le_pow 3 n hn; omega
    exact (Nat.mul_le_mul hL he).trans_eq (by ring)
  have hs : (L+1)*(b+2) + L*(n*2+(L+1)*(b+2)) ≤ 22*n^5 := by
    have h₁ : n*2 ≤ 2*n^4 := by have := Nat.le_self_pow (n := 4) (by decide) n; omega
    calc
      _ ≤ 10*n^4 + n*(2*n^4 + 10*n^4) := Nat.add_le_add hw
        (Nat.mul_le_mul (by omega) (Nat.add_le_add h₁ hw))
      _ ≤ _ := by
        rw [show n*(2*n^4 + 10*n^4) = 12*n^5 by ring]
        have := Nat.pow_le_pow_right hn (show 4 ≤ 5 by decide)
        omega
  calc
    _ ≤ n^a * n^2 * (22*n^5) + n^(a+7) :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) hs)
        (Nat.pow_le_pow_right hn (by omega))
    _ = _ := by rw [pow_add]; ring

theorem approxCost_le (K : ℕ) (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) (hb : b ≤ 8*n^3) :
    approxCost n L (n^K) b ≤ 28*n^(K+a+8) := by
  have hn : 0 < n := by omega
  have hd : drawCost n L (n^K) b ≤ 23*n^(K+a+8) := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ (show L ≤ n by omega))
      (estimateCost_le hL ha hb)).trans_eq ?_
    rw [pow_add, pow_add]
    ring
  have hc : L+(n^K+1)+2 ≤ 5*n^(K+1) := by
    have h₁ := Nat.le_self_pow (n := K+1) (by omega) n
    have h₂ := Nat.pow_le_pow_right hn (show K ≤ K+1 by omega)
    omega
  calc
    _ ≤ 23*n^(K+a+8) + n^2 * (n * (5*n^(K+1))) :=
      Nat.add_le_add hd (Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hc))
    _ ≤ _ := by
      rw [show n^2 * (n * (5*n^(K+1))) = 5*n^(K+4) by rw [pow_add, pow_add]; ring]
      have := Nat.pow_le_pow_right hn (show K+4 ≤ K+a+8 by omega)
      omega

theorem bitCount_poly (K : ℕ) (hL : L+1 ≤ n) :
    bitCount n L (n^K) n ≤ n^(K+4) := by
  calc
    _ ≤ L * n^K * n * n * L := bitCount_le ..
    _ ≤ n * n^K * n * n * n := by gcongr <;> omega
    _ = _ := by rw [pow_add]; ring

theorem total_bit_cost (K : ℕ) (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) :
    bitCount n L (n^K) n + approxCost n L (n^K) (trialCost L n) ≤ 29*n^(K+a+8) := by
  have hh := (bitCount_poly K hL).trans
    (Nat.pow_le_pow_right (show 0 < n by omega) (show K+4 ≤ K+a+8 by omega))
  have hh' := approxCost_le K hL ha (trialCost_le hL)
  omega

theorem fitsAll_approximate_poly {d : Ω → Data n} {t : Ω → ℝ} {C : Ω → Draws n L (n^K)}
    (hW : ∀ i j, (fun x => centered (d x) i j) ∈ S)
    (hC : DrawInputs S 0 C) (ht : t ∈ S)
    (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) :
    FitsAll S (28*n^(K+a+8)) 0
      (fun e : Fin n × Fin n => fun x => approximate (d x) (C x) (t x) e.1 e.2) :=
  (fitsAll_approximate hW hC ht).mono (approxCost_le K hL ha (Nat.zero_le _))

theorem fitsAll_bit_poly {d : Ω → Data n} {t : Ω → ℝ} {z : Ω → Bits n L (n^K) n}
    (hW : ∀ i j, (fun x => centered (d x) i j) ∈ S)
    (hz : BitInputs S z) (ht : t ∈ S)
    (hL : L+1 ≤ n) (ha : 2^(L+1) ≤ n^a) :
    FitsAll S (28*n^(K+a+8)) 0
      (fun e : Fin n × Fin n =>
        fun x => approximate (d x) (bitDraws (z x)) (t x) e.1 e.2) :=
  (fitsAll_bit_approximate hW hz ht).mono (approxCost_le K hL ha (trialCost_le hL))

end GraphClustering.Path.Color
end
