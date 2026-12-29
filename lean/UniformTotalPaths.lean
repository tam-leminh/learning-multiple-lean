module

public import UniformTotalWalk

/-! All-size arithmetic bounds for both versions of the randomized
path algorithm. The event estimates retain their polynomial tails. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
namespace GraphClustering.UniformTotal

open Degree LocalLaw PairTest Filter UniformWalk
variable {ℓ : ℕ} [NeZero ℓ] {δ R B₀ B₁ B₂ ρ G d M : ℝ}

theorem lemma18_known (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ) :
    ∃ (j k N a b : ℕ) (D c : ℝ), 0 < D ∧ 0 < c ∧ M+1 ≤ (j:ℝ) ∧
    ∀ n : ℕ, let L := Path.Basis.walkCutoff n B₂
      let A := Rate.generate ℓ n j k L
      (N ≤ n → Setup n k L B₂) ∧
      (∀ η : Param ℓ, InBox δ R η → ∀ g t z u,
        let r := Walk.known N ℓ n j k L g t z u η
        r.safe ∧ r.work + rawWork n ≤ a*(n+1)^b ∧
        r.value = (if N ≤ n then A.run η g t z u else 0) ∧
        (N ≤ n → Path.Raw.flips n j k L ≤ r.work ∧ r.value =
          Path.Color.approximate (Path.fromGraph η g (Rate.draw η g z)) (Path.Color.bitDraws u) t)) ∧
      (N ≤ n → ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
        Rate.Success j k P n B₁ B₂ G d D c M (97 + ℓ + Rate.penalty ℓ R)) := by
  obtain ⟨j,k,a,b,D,c,hD,hc,hj,hw⟩ :=
    lemma18_bits_rate_uniform (ℓ := ℓ) hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hw.and (setup k B₂))
  refine ⟨j,k,N,2*N+11+a+7+7,max (b+1) 2,D,c,hD,hc,hj,?_⟩
  intro n L A
  refine ⟨fun e => (hN n e).2,?_,fun e => (hN n e).1.2⟩
  intro η hη g t z u r
  let q := fun _ : N ≤ n => UniformDesign.Result.mk (A.run η g t z u) (A.Safe η g t z u) A.work
  have h (e : N ≤ n) := (hN n e).1.1 η hη
  obtain ⟨hs,hb,hx,hf⟩ := Walk.board_bound N n a b q (A.run η g t z u)
    (Path.Raw.flips n j k L)
    (fun e => ⟨(h e).safety g t z u,rfl,(h e).cost,(h e).seeds⟩)
  refine ⟨hs,hb,hx,fun e => ⟨hf e,?_⟩⟩
  exact hx.trans ((ite_eq_left e).trans ((h e).output g t z u))

theorem lemma18_fitted (hδ : 0 < δ) (hR : δ ≤ R)
    (h₀ : 0 ≤ B₀) (h₁ : B₀ < B₁) (h₂ : B₁ < B₂) (hB : B₂ < 1)
    (hρ : 0 < ρ) (hG : 0 < G) (hd : 0 < d) (hM : 0 < M) (Λ : ℝ)
    (hbox : {η : Param ℓ | InBox δ R η}.Nonempty) :
    ∃ (j k N a b : ℕ) (D c F : ℝ), 0 < D ∧ 0 < c ∧ 0 < F ∧
    ∀ n : ℕ, let L := Path.Basis.walkCutoff n B₂
      let f := UniformFit.fit (ℓ := ℓ) δ R n
      (N ≤ n → Setup n k L B₂) ∧
      (∀ g t z u, let r := Walk.fitted N ℓ n j k L g t z u (NetFit.scale_pos δ R) δ R
        r.safe ∧ r.work + rawWork n ≤ a*(n+1)^b ∧
        r.value = (if N ≤ n then
          Path.Color.approximate (Path.Raw.data f g z) (Path.Color.bitDraws u) t else 0) ∧
        (N ≤ n → Path.Raw.flips n j k L ≤ r.work)) ∧
      (N ≤ n → ∀ P : Population ℓ, InBox δ R P.η → |P.τ| ≤ 1 - ρ → P.B ≤ B₀ → P.ν^2 * P.Phi ≤ Λ →
        Path.Raw.Success j k P f n B₁ B₂ G d D c M F) := by
  obtain ⟨j,k,a,b,D,c,F,hD,hc,hF,hw⟩ :=
    lemma18_bits_fitted_uniform hδ hR h₀ h₁ h₂ hB hρ hG hd hM Λ hbox
  obtain ⟨N,hN⟩ := eventually_atTop.1 hw
  refine ⟨j,k,N,2*N+11+a+7+7,max (b+1) 2,D,c,F,hD,hc,hF,?_⟩
  intro n L f
  refine ⟨fun e => (hN n e).1.sizes,?_,fun e => (hN n e).2⟩
  intro g t z u
  let A := UniformWalk.generate ℓ n j k L (NetFit.scale_pos δ R)
  let q := fun _ : N ≤ n => UniformDesign.Result.mk (A.run δ R g t z u) (A.Safe δ R g t z u) A.work
  exact Walk.board_bound N n a b q
    (Path.Color.approximate (Path.Raw.data f g z) (Path.Color.bitDraws u) t)
    (Path.Raw.flips n j k L) fun e => ⟨(hN n e).1.safety g t z u,(hN n e).1.output g t z u,
      (hN n e).1.cost,(hN n e).1.seeds⟩

end GraphClustering.UniformTotal
