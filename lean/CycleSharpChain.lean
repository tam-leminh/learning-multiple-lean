module

public import CycleSharpChainBase
public import CycleDiagChainsProduct
public import CycleDiagNetCost

/-! Appendix P. Keep the fourth-root exponent from the fourth matrix
moment for every factor beyond the minimum component length. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.Cycle.Diag
open Matrix Finset

variable {D L n : ℝ} {s : ℕ}

private theorem internal_cost (hD : 1 ≤ D) (hn : 0 ≤ n) (s : ℕ) :
    (D^(1/4:ℝ) * n^(1/4:ℝ))^s ≤ D^s * n^((s:ℝ)/4) := by
  have hD' := zero_le_one.trans hD
  have hd : D^(1/4:ℝ) ≤ D :=
    (Real.rpow_le_rpow_of_exponent_le hD (by norm_num : (1/4:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one D)
  rw [mul_pow, ← Real.rpow_mul_natCast hn, show (1/4:ℝ)*s = (s:ℝ)/4 by ring]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd s) (by positivity)

private theorem path_scale (hD : 1 ≤ D) (hn : 0 ≤ n) (L : ℝ) (s : ℕ) :
    (D*L)^2 * (D^(1/4:ℝ) * n^(1/4:ℝ))^s ≤
      D^(s+2) * L^2 * n^((((s+2:ℕ):ℝ)-2)/4) := by
  refine (mul_le_mul_of_nonneg_left (internal_cost hD hn s) (sq_nonneg (D*L))).trans_eq ?_
  rw [show (((s+2:ℕ):ℝ)-2)/4 = (s:ℝ)/4 by push_cast; ring, pow_add]
  ring

private theorem loop_scale (hD : 1 ≤ D) (hn : 0 < n) (s : ℕ) :
    Real.sqrt D * n * (D^(1/4:ℝ) * n^(1/4:ℝ))^s ≤
      D^(s+3) * n^(1 + (((s+3:ℕ):ℝ)-3)/4) := by
  have hD' := zero_le_one.trans hD
  have hs : Real.sqrt D ≤ D^3 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  refine (mul_le_mul (mul_le_mul_of_nonneg_right hs hn.le) (internal_cost hD hn.le s)
    (by positivity) (by positivity)).trans_eq ?_
  rw [show (((s+3:ℕ):ℝ)-3)/4 = (s:ℝ)/4 by push_cast; ring, pow_add,
    Real.rpow_add hn, Real.rpow_one]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two outer matrices act on their own endpoint vectors. This
estimate allows different endpoint vectors and matrices. -/
theorem sharp_path (M : Fin (s+2) → Matrix ι ι ℝ) (u v : ι → ℝ)
    (hD : 1 ≤ D) (hH : ∀ i, (M i).IsSymm)
    (h4 : ∀ i, ((M i)^4).trace ≤ D * Fintype.card ι)
    (hu : Real.sqrt ((M 0 *ᵥ u) ⬝ᵥ (M 0 *ᵥ u)) ≤ D*L)
    (hv : Real.sqrt ((M (Fin.last (s+1)) *ᵥ v) ⬝ᵥ (M (Fin.last (s+1)) *ᵥ v)) ≤ D*L) :
    |contract false M u v| ≤ D^(s+2) * L^2 * (Fintype.card ι : ℝ)^((((s+2:ℕ):ℝ)-2)/4) := by
  let N : Fin s → Matrix ι ι ℝ := fun i => M i.castSucc.succ
  have hh (J : Matrix ι ι ℝ) (hj : J ∈ List.ofFn N) :
      J.IsSymm ∧ (J^4).trace ≤ D * Fintype.card ι := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨hH _, h4 _⟩
  have h := row_path_bound (zero_le_one.trans hD) (hH 0) hu hv (List.ofFn N) hh
  rw [List.length_ofFn] at h
  rw [contract_path, List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, List.prod_cons,
    List.prod_append, List.prod_singleton, ← Matrix.mul_assoc, Fin.succ_last]
  exact h.trans (path_scale hD (Nat.cast_nonneg _) _ _)

/-- The first two matrices are grouped before applying Cauchy–Schwarz
against the rest of the loop. No factor commutations are used. -/
theorem sharp_loop (M : Fin (s+3) → Matrix ι ι ℝ) (u v : ι → ℝ)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D) (hH : ∀ i, (M i).IsSymm)
    (h2 : ∀ i, ((M i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((M i)^4).trace ≤ D * Fintype.card ι) :
    |contract true M u v| ≤ D^(s+3) * (Fintype.card ι : ℝ)^(1 + (((s+3:ℕ):ℝ)-3)/4) := by
  let N : Fin s → Matrix ι ι ℝ := fun i => M i.succ.succ.succ
  have hh (J : Matrix ι ι ℝ) (hj : J ∈ List.ofFn N) :
      J.IsSymm ∧ (J^4).trace ≤ D * Fintype.card ι := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact ⟨hH _, h4 _⟩
  let b := (0 : Fin (s+2)).succ
  let c := (0 : Fin (s+1)).succ.succ
  have h := row_loop_bound (zero_le_one.trans hD) (hH 0) (hH b) (hH c)
    (h4 0) (h4 b) (h2 c) (List.ofFn N) hh
  rw [List.length_ofFn] at h
  rw [contract_loop, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ]
  simp only [List.prod_cons, ← Matrix.mul_assoc]
  exact h.trans (loop_scale hD (Nat.cast_pos.mpr hn) _)

variable {α τ : Type*}

/-- One factor between means is kept exactly. A short loop costs a single
dimension. Every excess factor in a longer chain costs a fourth root. -/
theorem sharp_chain_bound {s : ℕ} (loop : Bool) (T : Fin (s+1) → τ)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ)
    (hl : loop = true → 0 < s) (hn : 0 < Fintype.card ι) (hD : 1 ≤ D)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |contract loop (fun i => H (T i)) (X (T 0)) (X (T (Fin.last s)))| ≤
      sharpCost loop (s+1) D L (Fintype.card ι) (X (T 0) ⬝ᵥ (H (T 0) *ᵥ X (T 0))) := by
  cases loop with
  | false =>
    cases s with
    | zero =>
      rw [contract_single]
      simp [sharpCost]
    | succ s =>
      have h := sharp_path (s := s) (fun i => H (T i)) (X (T 0)) (X (T (Fin.last (s+1))))
        hD (fun i => hH _) (fun i => h4 _) (hX _) (hX _)
      rw [sharpCost, ite_eq_right (by decide : false ≠ true), ite_eq_right (by omega : s+1+1 ≠ 1)]
      exact h
  | true =>
    cases s with
    | zero => exact (lt_irrefl 0 (hl rfl)).elim
    | succ s =>
      cases s with
      | zero =>
        rw [contract_double]
        exact short_row_loop (hH _) (hH _) (h2 _) (h2 _)
      | succ s =>
        have h := sharp_loop (s := s) (fun i => H (T i)) (X (T 0))
          (X (T (Fin.last (s+2)))) hn hD (fun i => hH _) (fun i => h2 _) (fun i => h4 _)
        rw [sharpCost, ite_eq_left rfl, ite_eq_right (by omega : s+1+1+1 ≠ 2)]
        exact h

/-- The mate of the last entry lies on the same trace and therefore
provides the correct input vector for the last matrix. -/
theorem sharp_component_bound {m f : α → α} (p : Pieces m f) (t : α → τ)
    (H : τ → Matrix ι ι ℝ) (X : τ → ι → ℝ) (c : p.C)
    (hm : ∀ a, t (m a) = t a) (hl : p.loop c = true → 0 < p.len c)
    (hn : 0 < Fintype.card ι) (hD : 1 ≤ D) (_hL : 1 ≤ L)
    (hH : ∀ i, (H i).IsSymm) (h2 : ∀ i, ((H i)^2).trace = Fintype.card ι)
    (h4 : ∀ i, ((H i)^4).trace ≤ D * Fintype.card ι)
    (hX : ∀ i, Real.sqrt ((H i *ᵥ X i) ⬝ᵥ (H i *ᵥ X i)) ≤ D * L) :
    |component p t H X c| ≤ sharpCost (p.loop c) (p.len c+1) D L (Fintype.card ι)
      (X (t (p.slots ⟨c,0,false⟩)) ⬝ᵥ
        (H (t (p.slots ⟨c,0,false⟩)) *ᵥ X (t (p.slots ⟨c,0,false⟩)))) := by
  rw [component, ← p.mate, hm]
  exact sharp_chain_bound (p.loop c) (fun i => t (p.slots ⟨c,i,false⟩)) H X hl hn hD hH h2 h4 hX

end GraphClustering.Cycle.Diag
end
