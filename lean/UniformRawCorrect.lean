module

public import UniformRawProgram

/-! Entrywise correctness for every input. The scale guard used for scoring is
not required here, because the normalization program also handles zero scale. -/

@[expose] public section
namespace GraphClustering.UniformRaw

open Degree Inference GraphSample
variable {ℓ n L R m p K : ℕ} [NeZero ℓ]

theorem evaluate (F : Classes ℓ) (hn : 0 < n) (g : Graph n) (z : BitPosterior.Words n)
    (b : Path.Color.Bits n L R n) (e : Triple ℓ) :
    let a := generate ℓ n L R (NetFit.scale_pos F.δ F.R)
    let A := Path.Approx.raw (BitPosterior.data F g z) (Path.Color.bitDraws b)
      (Path.fromTriple (CandidateNet.fit F g) e)
    a.Safe F g z b e ∧ a.run F g z b e = ⟨A,Path.Z A,Path.normalized A⟩ := by
  intro a A
  have he : a.paths F g z b e =
      Path.Color.approximate (BitPosterior.data F g z) (Path.Color.bitDraws b) e.2.2 := by
    simp only [Program.paths,a,generate,matrix_eq F g hn z,UniformColors.generate_eval]
    exact UniformPathDP.run_eq _ _ _
  have hr : a.raw F g z b e = A := by
    rw [Program.raw,he]
    exact raw_eq F g hn z e _
  refine ⟨⟨stage_safe F g hn z e _, UniformColors.generate_safe b,
    UniformPathDP.generate_safe _ _ _, normalize_safe _ hn⟩, ?_⟩
  rw [Program.run,hr]
  exact normalize_correct _ (Path.Approx.raw_symm _ _ _)

theorem correct (F : Classes ℓ) (hn : 0 < n) (B : ℝ) (g : Graph n)
    (z : BitPosterior.Words n) (b : Path.Color.Bits n (Path.Basis.walkCutoff n B) R n)
    (e : Triple ℓ) :
    let a := generate ℓ n (Path.Basis.walkCutoff n B) R (NetFit.scale_pos F.δ F.R)
    let A := GraphApprox.rawMatrix F B (Path.Color.bitDraws b) g (BitPosterior.draws F g z) e
    a.Safe F g z b e ∧ a.run F g z b e = ⟨A,Path.Z A,Path.normalized A⟩ :=
  evaluate F hn g z b e

theorem packet (F : Classes ℓ) (hn : 0 < n) {B : ℝ}
    (u : GraphPacket.Input ℓ m n p K B) (r : Fin m) :
    let a := generate ℓ n (Path.Basis.walkCutoff n B) (n^K) (NetFit.scale_pos F.δ F.R)
    a.Safe F (u.Y.1 r) (u.bits r) (u.z r) u.e ∧
      (a.run F (u.Y.1 r) (u.bits r) (u.z r) u.e).pair =
        (u.scale F r,Path.normalized (u.raw F r)) := by
  have h := correct F hn B (u.Y.1 r) (u.bits r) (u.z r) u.e
  exact ⟨h.1,congrArg Output.pair h.2⟩

end GraphClustering.UniformRaw
