module

public import NetEvalError
public import NetEvalCost

/-! Arithmetic evaluation for the grids in Appendices N and O.
The expression is chosen before the parameter and candidate. All
internal divisions on the admitted box have positive denominators. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter
namespace GraphClustering.NetEval

open Degree

variable {ℓ n J k : ℕ} {δ R τ B : ℝ} {η : Param ℓ} {e : Triple ℓ}


section Composition

variable {α β X Y : Type*}

theorem Expr.safe_bind {w : α → Expr β} {ρ : β → ℝ} (t : Expr α)
    (hw : ∀ a, (w a).safe ρ) (ht : t.safe (fun a => (w a).eval ρ)) :
    (t.bind w).safe ρ := by
  induction t <;> simp_all [Expr.bind, Expr.safe, Expr.eval_bind]

/-- Composition preserves the positivity checks provided the intermediate
inputs lie in the domain of the outer computation. -/
theorem Checked.comp {ρ : X → α → ℝ} {σ : Y → β → ℝ} {P : X → Prop} {Q : Y → Prop}
    {φ : X → Y} {F : Y → ℝ} {A B : ℕ}
    (hF : Checked σ Q F A) (hφ : ∀ b, Checked ρ P (fun x => σ (φ x) b) B)
    (hQ : ∀ x, P x → Q (φ x)) :
    Checked ρ P (fun x => F (φ x)) (A*(B+1)) := by
  obtain ⟨t,ht,hw,he,hs⟩ := hF
  choose w hw' using hφ
  have hwval (x : X) : (fun b => (w b).eval (ρ x)) = σ (φ x) :=
    funext fun b => (hw' b).2.2.1 x
  refine ⟨t.bind w, t.field_bind w ht (fun b => (hw' b).1),
    (Expr.ops_bind (fun b => (hw' b).2.1) _).trans (Nat.mul_le_mul_right _ hw), ?_, ?_⟩
  · intro x
    rw [Expr.eval_bind, hwval, he]
  · intro x hx
    apply Expr.safe_bind _ (fun b => (hw' b).2.2.2 x hx)
    rw [hwval]
    exact hs _ (hQ x hx)

end Composition

def approxFirst (n J : ℕ) (η : Param ℓ) (k : Fin (2*ℓ)) : ℝ :=
  approxMass n J η k.val

variable [NeZero ℓ]

theorem approxMass_error (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) (k : ℕ) :
    |approxMass n J η k - mass η k| ≤ R^2 / (n:ℝ)^J := by
  have hw := mass_hasSum hη
  have hm : mass η k ≤ 1 :=
    (hw.summable.le_tsum k (fun j _ => (mass_pos hδ hη j).le)).trans_eq hw.tsum_eq
  exact (approxMass_bounds hδ hη hn hJ k).2.abs_sub.trans
    (mul_le_of_le_one_right (err_nonneg _ _ _) hm)

theorem approxFirst_error (hδ : 0 < δ) (hη : InBox δ R η)
    (hn : R < (n:ℝ)) (hJ : 0 < J) :
    dist (approxFirst n J η) (first η) ≤ R^2 / (n:ℝ)^J := by
  refine (dist_pi_le_iff (by positivity)).mpr fun k => ?_
  rw [Real.dist_eq]
  exact approxMass_error hδ hη hn hJ k.val

omit [NeZero ℓ] in
theorem energyReady_of_box (hδ : 0 < δ) (hη : InBox δ R η) (he : Admissible η τ B e)
    (hB : B < 1) (hn : 0 < n) (hR : R < (n:ℝ)) (hJ : 0 < J) :
    EnergyReady n J (η,e) :=
  ⟨⟨hn,hJ,δ,R,hδ,hη,hR⟩, denom_pos he hB⟩

/-- A uniform precision-J expression, with operation count including
the construction of the integers used in the powers and factorials. -/
theorem energy_certificate (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) (hJ : 0 < J) :
    ∀ᶠ n : ℕ in atTop, ∃ t : Expr (Slot ℓ), t.field ∧
      t.ops ≤ 1280*(ℓ+1)^2*(n+1)^(2*J+1) ∧
      ∀ (η : Param ℓ) (e : Triple ℓ), InBox δ R η → Admissible η τ B e →
        t.safe (input (η,e)) ∧ t.eval (input (η,e)) = energy n J η e ∧
        |t.eval (input (η,e)) - rawProduct η e e| ≤ accuracy R B / (n:ℝ)^J := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop R), energy_error ℓ hδ R hτ hB hJ] with n hn hR herr
  obtain ⟨t,hf,hw,hval,hs⟩ := energy_poly ℓ n hJ
  refine ⟨t,hf,hw,?_⟩
  intro η e hη he
  exact ⟨hs _ (energyReady_of_box hδ hη he hB hn hR hJ), hval _,
    by rw [hval]; exact herr η e hη he⟩

theorem approx_certificate (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n : ℕ in atTop, ∃ t : Expr (Slot ℓ), t.field ∧
      t.ops ≤ 1280*(ℓ+1)^2*(n+1)^9 ∧
      ∀ (η : Param ℓ) (e : Triple ℓ), InBox δ R η → Admissible η τ B e →
        t.safe (input (η,e)) ∧ t.eval (input (η,e)) = approx n η e ∧
        |t.eval (input (η,e)) - rawProduct η e e| ≤ 1 / (n:ℝ) := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop R), approx_error ℓ hδ R hτ hB] with n hn hR herr
  obtain ⟨t,hf,hw,hval,hs⟩ := approx_checked ℓ n
  refine ⟨t,hf,hw,?_⟩
  intro η e hη he
  exact ⟨hs _ (energyReady_of_box hδ hη he hB hn hR (by decide : 0 < 4)), hval _,
    by rw [hval]; exact herr η e hη he⟩

/-- Evaluate individual posterior probabilities using only the degree-law
inputs. All slots for candidate parameters are filled with zero. -/
def lawInput (η : Param ℓ) : Slot ℓ → ℝ := input (η,0)

theorem posterior_certificate (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ J : ℕ, 0 < J → ∀ k ≤ n, ∀ i : Fin ℓ,
      ∃ t : Expr (Slot ℓ), t.field ∧ t.ops ≤ 90*(ℓ+1)*(n+1)^(2*J) ∧
      ∀ η : Param ℓ, InBox δ R η →
        t.safe (lawInput η) ∧ t.eval (lawInput η) = approxPosterior n J η k i ∧
        |t.eval (lawInput η) - posterior η k i| ≤ R^2 / (n:ℝ)^J := by
  filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop R)] with n hn hR
  intro J hJ k hk i
  obtain ⟨t,hf,hw,hval,hs⟩ := posterior_checked i hJ hk
  refine ⟨t,hf,hw,?_⟩
  intro η hη
  exact ⟨hs (η,0) ⟨hn,hJ,δ,R,hδ,hη,hR⟩, hval (η,0),
    by rw [lawInput,hval]; exact approxPosterior_error hδ hη hR hJ k i⟩

end GraphClustering.NetEval
end
