module

public import CycleDiagBlockLayout

/-! A valid matching induces a length-preserving involution on the
ordered blocks. A fixed block consists entirely of mean positions. -/

@[expose] public section
noncomputable section
open Finset
namespace GraphClustering.Cycle.Diag.Cut.Layout

variable {τ : Type*} {M : ℕ} {k : τ → Order M} {f : Pts k → Pts k} {mix : Bool}
    (D : Layout k f)

structure Pairing where
  partner : Blocks D.d → Blocks D.d
  rev : Blocks D.d → Bool
  same : ∀ b, D.len (partner b) = D.len b
  act : ∀ b t, t < D.len b → f (D.point b t) =
    D.point (partner b) (if rev b then D.len b - 1 - t else t)

private theorem partner_at (hv : Valid k mix f) (b : Blocks D.d) :
    ∃ (c : Blocks D.d) (r : Bool), D.len c = D.len b ∧
      ∀ i < D.len b, f (D.point b i) = D.point c (if r then D.len b-1-i else i) := by
  obtain ⟨r,Y,hY,hact⟩ := (D.run b).partner hv
  obtain ⟨c,j,hj,hc⟩ := D.cover (Y 0)
  have hz : j = 0 := ((D.run c).incoming hj).mp (by rw [hc]; exact hY.first)
  subst j
  obtain ⟨hlen,he⟩ := (D.run c).unique hY hc
  refine ⟨c,r,hlen,fun i hi => (hact i hi).trans (he _ ?_).symm⟩
  split <;> omega

theorem pairing_exists (hv : Valid k mix f) : Nonempty D.Pairing := by
  choose partner rev h using D.partner_at hv
  exact ⟨⟨partner,rev,fun b => (h b).1,fun b => (h b).2⟩⟩

namespace Pairing
variable {D} (Q : D.Pairing)

def offset (b : Blocks D.d) (t : ℕ) : ℕ :=
  if Q.rev b then D.len b - 1 - t else t

theorem offset_lt (b : Blocks D.d) {i : ℕ} (hi : i < D.len b) :
    Q.offset b i < D.len (Q.partner b) := by
  rw [Q.same, offset]
  split <;> omega

variable [Fintype τ]

theorem inv (hv : Valid k mix f) : Function.Involutive Q.partner := by
  intro b
  have h₁ := Q.offset_lt b (D.positive b)
  have h₂ := Q.offset_lt (Q.partner b) h₁
  have he : f (D.point b 0) = D.point (Q.partner b) (Q.offset b 0) := Q.act _ _ (D.positive b)
  apply D.point_inj h₂ (D.positive b)
  exact (Q.act _ _ h₁).symm.trans ((congrArg f he.symm).trans (hv.inv _))

theorem fixed_at (hv : Valid k mix f) (b : Blocks D.d) {i : ℕ} (hi : i < D.len b) :
    f (D.point b i) = D.point b i ↔ Q.partner b = b := by
  constructor
  · intro he
    exact D.point_inj (Q.offset_lt b hi) hi ((Q.act b i hi).symm.trans he)
  · intro hc
    by_contra hn
    apply hv.cross _ hn
    rw [Q.act b i hi, hc]
    rfl

end Pairing
end GraphClustering.Cycle.Diag.Cut.Layout
end
