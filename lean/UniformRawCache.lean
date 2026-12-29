module

public import UniformRawCacheExec

/-! A complete arithmetic pass from the graph and independent seed words
to the raw matrix, scale and entries of the normalized operator. Before
reading any observations the integer setup determines both loop limits. -/

@[expose] public section
namespace GraphClustering.UniformRaw

open Filter Degree GraphSample Inference
open Path.Basis (walkCutoff walkCutoff_spec)
open UniformColors (repetitions setupWork)
open UniformColors.Cutoff (run program)
open GraphSweepCost (Poly rows const)
variable {ℓ n L R : ℕ} {B : ℝ}

theorem full_bound (F : Classes ℓ) (K P : ℕ) :
    Poly (fun n _ => (17+2*K)*(n+1)^2 + 2*budget F n P) :=
  ((const (17+2*K)).mul ((rows.add (const 1)).pow 2)).add
    ((const 2).mul (budget_poly F P))

variable [NeZero ℓ]

theorem uniform (F : Classes ℓ) (K : ℕ) (h₀ : 0 < B) (h₁ : B < 1) :
    ∃ C d : ℕ, ∀ᶠ n : ℕ in atTop,
      let L := walkCutoff n B
      let u := generate ℓ n L (n^K) (NetFit.scale_pos F.δ F.R)
      run n B = L ∧ (program n).safe (fun _ => B) ∧
      (program n).eval (fun _ => B) = (L:ℝ) ∧
      (repetitions n K).safe (fun _ => B) ∧
      (repetitions n K).eval (fun _ => B) = ((n^K : ℕ):ℝ) ∧
      seedSize n L (n^K) = BitPosterior.bitCount 1 n + Path.Color.bitCount n L (n^K) n ∧
      seedSize n L (n^K) ≤ u.work ∧
      setupWork n K + 2*u.work ≤ C*(n+1)^d ∧
      ∀ (g : Graph n) (z : BitPosterior.Words n) (b : Path.Color.Bits n L (n^K) n)
        (e : Triple ℓ),
        let X := Cache.execute u F g z b e
        let A := GraphApprox.rawMatrix F B (Path.Color.bitDraws b) g (BitPosterior.draws F g z) e
        X.safe ∧ X.value = u.run F g z b e ∧
        X.value = ⟨A,Path.Z A,Path.normalized A⟩ ∧
        X.value.normalized = Replicate.entries (Replicate.operator (Path.normalized A)) ∧
        X.work = u.work ∧ setupWork n K + (X.work + X.writes) ≤ C*(n+1)^d := by
  obtain ⟨a,ha⟩ := Path.Color.table_length_power h₀ h₁
  obtain ⟨C,d,hpoly⟩ := full_bound F K (K+a+8)
  refine ⟨C,d,?_⟩
  filter_upwards [ha,UniformColors.setup K B] with n h hs
  intro L u
  obtain ⟨hlen,ht⟩ := h L (walkCutoff_spec n h₀ h₁).2.2
  obtain ⟨hr,he,hR,hc,hS,hw⟩ := hs
  have hm : setupWork n K + 2*u.work ≤ C*(n+1)^d :=
    (Nat.add_le_add hw (Nat.mul_le_mul_left 2 (work_direct F K hlen ht))).trans (hpoly n 0)
  refine ⟨hr,hc,he,hS,hR,seed_eq ..,seed_le u,hm,?_⟩
  intro g z b e X A
  obtain ⟨h1,h2⟩ := correct F (by omega) B g z b e
  have hv : X.value = u.run F g z b e := Cache.execute_value ..
  refine ⟨Cache.execute_safe _ _ _ _ _ _ h1,hv,hv.trans h2,?_,Cache.execute_work ..,
    (Nat.add_le_add_left (Cache.execute_bound ..) _).trans hm⟩
  rw [hv,h2,Replicate.entries_operator]

end GraphClustering.UniformRaw
