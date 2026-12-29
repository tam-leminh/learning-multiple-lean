module

public import UniformWalkOutput

/-! Uniform arithmetic implementation of the randomized path conclusion
in Lemma 18, with the explicit dyadic fit on the separated box.
The same graph and finite words work for every t in the event. -/

@[expose] public section
namespace GraphClustering.UniformWalk

open Degree LocalLaw PairTest Replicate Filter
variable {n ℓ j k L a b work : ℕ} {δ R B₀ B₁ B₂ ρ G d M : ℝ}

abbrev Args (n j k L : ℕ) (X : Type) :=
  Graph n → ℝ → Path.Raw.Words n j → Path.Color.Bits n L (n^k) n → X

/-- The running cost includes both the preliminary size calculations and
the random bits. Safety and exact output hold even outside the event. -/
structure Implements [NeZero ℓ] (n j k L a b : ℕ) (B : ℝ)
    (f : Path.Raw.Histogram ℓ → Param ℓ)
    (run : Args n j k L (Path.Mat n)) (safe : Args n j k L Prop) (work : ℕ) : Prop where
  sizes : Setup n k L B
  seeds : Path.Raw.flips n j k L ≤ work
  cost : work ≤ a*(n+1)^b
  safety : ∀ g t z u, safe g t z u
  output : ∀ g t z u, run g t z u =
    Path.Color.approximate (Path.Raw.data f g z) (Path.Color.bitDraws u) t

variable [NeZero ℓ] {run : Args n j k L (Path.Mat n)} {safe : Args n j k L Prop}
  {f : Path.Raw.Histogram ℓ → Param ℓ}

/-- The candidate matrix used in the simultaneous statistical bounds
is the generated output with the two supplied vertex arrays. -/
theorem Implements.event_output (h : Implements n j k L a b B₂ f run safe work)
    (w : Path.Raw.Point n ℓ × Path.Raw.Words n j)
    (u : Path.Color.Bits n L (n^k) n) (e : Path.Candidate) :
    let θ := fun g : Graph n => f (histogram ℓ g)
    let v := Path.Raw.generate θ w
    let s := Path.fromGraph (θ v.1.2.1) v.1.2.1 v.1.2.2
    raw (run w.1.2.1 e.t w.2 u) (e.g ∘ Path.degree s) (e.h ∘ Path.degree s) =
      Path.Approx.raw s (Path.Color.bitDraws u) e := by
  intro θ v s
  exact raw_eq (X := fun t => run w.1.2.1 t w.2 u)
    (s := s) (C := Path.Color.bitDraws u) (fun t => h.output _ t _ _) e

theorem Implements.candidate_cost (h : Implements n j k L a b B₂ f run safe work) :
    work + rawWork n ≤ (a+7)*(n+1)^(max b 2) := with_raw h.cost

/-- The supplied real class constants are δ, R and exp(-1/scale).
The code generator takes the corresponding positive integer scale. Its
output and cost are independent of the underlying population. -/
theorem lemma18_bits_fitted_uniform (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ (j k a b : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ᶠ n : ℕ in atTop,
      let L := Path.Basis.walkCutoff n B₂
      let A := generate ℓ n j k L (NetFit.scale_pos δ R)
      let f := UniformFit.fit (ℓ := ℓ) δ R n
      Implements n j k L a b B₂ f (A.run δ R) (A.Safe δ R) A.work ∧
      ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
        Path.Raw.Success j k P f n B₁ B₂ G d D c M F := by
  obtain ⟨j,k,p,D,c,F,hD,hc,hF,hw⟩ :=
    Path.Raw.dyadic_bits hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ hbox
  obtain ⟨a,b,hcost⟩ := polynomial ℓ (NetFit.scale δ R) j k p
  refine ⟨j,k,a,b,D,c,F,hD,hc,hF,?_⟩
  filter_upwards [hw,setup k B₂,eventually_gt_atTop 0] with n hn hs hn'
  intro L A f
  exact ⟨⟨hs,(bits_eq ..).symm.le.trans (bits_le A),
    (generate_bound ℓ j (NetFit.scale_pos δ R) hn' hn.1).trans (hcost n),
    fun g t z u => (generate_correct hδ hR hbox hn' g t z u).1,
    fun g t z u => (generate_correct hδ hR hbox hn' g t z u).2.2⟩,hn.2⟩

end GraphClustering.UniformWalk
