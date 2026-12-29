module

public import UniformRawCorrect
public import UniformPathDP
public import UniformColorsSetup

/-! Uniform arithmetic and random-bit cost of one graph pass with all path
tables. The direct bound uses only integer inequalities for the cutoff. -/

@[expose] public section
namespace GraphClustering.UniformRaw

open Degree Inference GraphSample
variable {ℓ n L R K P a : ℕ} [NeZero ℓ]

omit [NeZero ℓ] in
theorem seed_le (u : Program ℓ n L R) : seedSize n L R ≤ u.work := by
  have h : n * UniformBits.width (n^3) ≤ u.setup.pass.work := by
    rw [UniformBits.width_eq,UniformDyadic.Pass.work]
    exact (Nat.mul_le_mul_left n (Nat.le_add_left _ _)).trans (Nat.le_add_left _ _)
  have h' : n * UniformBits.width (n^3) ≤ u.setup.work := by
    rw [Stage.work]
    omega
  have hc : UniformColors.seedSize n L R n ≤ u.colors.work := Nat.le_add_right _ _
  exact (Nat.add_le_add h' hc).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem work_le (F : Classes ℓ) (hn : 0 < n) (hp : Path.Color.BitProgram n L K P) :
    (generate ℓ n L (n^K) (NetFit.scale_pos F.δ F.R)).work ≤ budget F n P :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (stage_work hn ℓ (NetFit.scale_pos F.δ F.R)) (UniformColors.work_poly hp))
    (UniformPathDP.work_poly_all hp)) (normalize_work n)

theorem work_direct (F : Classes ℓ) (K : ℕ) (hlen : L+1 ≤ n) (ht : 2^(L+1) ≤ n^a) :
    (generate ℓ n L (n^K) (NetFit.scale_pos F.δ F.R)).work ≤ budget F n (K+a+8) := by
  have hd := UniformPathDP.polynomial K hlen ht
  have h : (UniformPathDP.generate n L (n^K)).work ≤
      1000*n^(K+a+8) + 2*n^2 := hd.trans (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (stage_work (by omega : 0 < n) ℓ (NetFit.scale_pos F.δ F.R))
    (UniformColors.work_direct K hlen ht)) h) (normalize_work n)

end GraphClustering.UniformRaw
