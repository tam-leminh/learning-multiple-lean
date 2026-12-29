module

public import UniformRateCodeDraw

/-! For variable weights and rates the integer generator needs neither
a grid of possible rates nor preloaded exponentials. The same exponent j
controls both the elementary approximation and posterior word precision. -/

@[expose] public section
namespace GraphClustering.UniformWalk.Rate

open Degree
variable {ℓ n j k L p a b : ℕ} [NeZero ℓ] {η : Param ℓ} {δ R B : ℝ}

theorem generate_correct (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n)
    (hR : R < (n:ℝ)) (hj : 0 < j) (g : Graph n) (t : ℝ) (z : Path.Raw.Words n j)
    (u : Path.Color.Bits n L (n^k) n) :
    let A := generate ℓ n j k L
    A.Safe η g t z u ∧ A.run η g t z u =
      Path.Color.approximate (Path.fromGraph η g (draw η g z)) (Path.Color.bitDraws u) t := by
  dsimp only [Program.Safe,Program.run]
  rw [rates_eval]
  obtain ⟨hs,hm⟩ := prepare_correct hδ hη hn hR hj g z
  refine ⟨⟨base_safe hn j η.2, hs, UniformColors.generate_safe u,
    UniformPathDP.generate_safe _ _ _⟩,?_⟩
  change (UniformPathDP.generate n L (n^k)).run
    ((Known.prepare ℓ n j).matrix η (values n j η) g z)
    ((UniformColors.generate n L (n^k) n).eval u) t = _
  rw [hm, UniformColors.generate_eval]
  exact UniformPathDP.run_eq _ _ _

/-- The generated program has polynomial work including all the
independent fair bits and produces the stated randomized matrix. -/
structure Implements (n j k L a b : ℕ) (B : ℝ) (η : Param ℓ) : Prop where
  sizes : Setup n k L B
  seeds : Path.Raw.flips n j k L ≤ (generate ℓ n j k L).work
  cost : (generate ℓ n j k L).work ≤ a*(n+1)^b
  safety : ∀ g t z u, (generate ℓ n j k L).Safe η g t z u
  output : ∀ g t z u, (generate ℓ n j k L).run η g t z u =
    Path.Color.approximate (Path.fromGraph η g (draw η g z)) (Path.Color.bitDraws u) t

theorem implements (hδ : 0 < δ) (hη : InBox δ R η) (hn : 0 < n)
    (hR : R < (n:ℝ)) (hj : 0 < j) (hp : Path.Color.BitProgram n L k p)
    (hs : Setup n k L B) (hw : bound ℓ j k p n ≤ a*(n+1)^b) :
    Implements n j k L a b B η :=
  ⟨hs,(bits_eq ..).symm.le.trans (bits_le _), (generate_bound ℓ j hp).trans hw,
    fun g t z u => (generate_correct hδ hη hn hR hj g t z u).1,
    fun g t z u => (generate_correct hδ hη hn hR hj g t z u).2⟩

theorem Implements.event_output (h : Implements n j k L a b B η)
    (g : Graph n) (z : Path.Raw.Words n j) (u : Path.Color.Bits n L (n^k) n)
    (e : Path.Candidate) :
    let s := Path.fromGraph η g (draw η g z)
    raw ((generate ℓ n j k L).run η g e.t z u) (e.g ∘ Path.degree s) (e.h ∘ Path.degree s) =
      Path.Approx.raw s (Path.Color.bitDraws u) e := by
  intro s
  exact raw_eq (X := fun t => (generate ℓ n j k L).run η g t z u)
    (s := s) (C := Path.Color.bitDraws u) (fun t => h.output g t z u) e

theorem Implements.candidate_cost (h : Implements n j k L a b B η) :
    (generate ℓ n j k L).work + rawWork n ≤ (a+7)*(n+1)^(max b 2) := with_raw h.cost

end GraphClustering.UniformWalk.Rate
