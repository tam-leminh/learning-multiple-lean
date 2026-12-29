module

public import NetWorkChecks

/-! Expressions for one mesh point. First check the mass, then validity and
the inexpensive input constraints. Only after both pass can the strength
expression run. The returned record contains all parameters and the estimate. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ n : ℕ} {δ R τ₀ τ B : ℝ} {g : Given} {i : Index ℓ n}


abbrev Packet (ℓ : ℕ) := Triple ℓ × ℝ

def pack (x : Args ℓ) (e : Triple ℓ) : Packet ℓ := (e,covariance x.fit e)

structure Row (ℓ : ℕ) where
  mass : Expr (Source ℓ)
  guard : Expr (Source ℓ)
  strength : Expr (Source ℓ)
  q : Fin ℓ → Expr (Source ℓ)
  r : Fin ℓ → Expr (Source ℓ)
  interaction : Expr (Source ℓ)
  cov : Expr (Source ℓ)

def Row.packet (a : Row ℓ) (x : Args ℓ) : Packet ℓ :=
  ((fun j => (a.q j).eval (env x), fun j => (a.r j).eval (env x), a.interaction.eval (env x)),
    a.cov.eval (env x))

def Row.run (a : Row ℓ) (x : Args ℓ) : Option (Packet ℓ) :=
  if 1 ≤ a.mass.eval (env x) then
    if 1 ≤ a.guard.eval (env x) then
      if 1 ≤ a.strength.eval (env x) then some (a.packet x) else none
    else none
  else none

def Row.Safe (a : Row ℓ) (x : Args ℓ) : Prop :=
  a.mass.safe (env x) ∧ (1 ≤ a.mass.eval (env x) →
  a.guard.safe (env x) ∧ (1 ≤ a.guard.eval (env x) →
  a.strength.safe (env x) ∧ (1 ≤ a.strength.eval (env x) →
  (∀ j, (a.q j).safe (env x)) ∧ (∀ j, (a.r j).safe (env x)) ∧
    a.interaction.safe (env x) ∧ a.cov.safe (env x))))

/-- Charge every scalar tree even on a rejection. The additional budget pays
for the three comparisons with one, branches, loop steps and record writes. -/
def Row.work (a : Row ℓ) :=
  charge a.mass + charge a.guard + charge a.strength + charge a.interaction + charge a.cov +
    (∑ j, (charge (a.q j) + charge (a.r j))) + 8*ℓ + 24

def rowBound (ℓ n : ℕ) :=
  2 * (1 + massOps ℓ + 3) + 2 * guardOps ℓ + 2 * strengthOps ℓ n +
    2 * pointOps ℓ + 2 * covOps ℓ + ℓ * (2 * pointOps ℓ + 2 * pointOps ℓ) + 8*ℓ + 24

structure Row.Correct (a : Row ℓ) (τ₀ τ B : ℝ) (g : Given) (i : Index ℓ n) (x : Args ℓ) : Prop where
  safe : a.Safe x
  mass : 1 ≤ a.mass.eval (env x) ↔ pass g i x
  guard : 1 ≤ a.mass.eval (env x) → (1 ≤ a.guard.eval (env x) ↔ Guard τ₀ τ B g i x)
  output : a.run x = (entry x.fit τ₀ τ B g x.info (x.M * x.s^2) i).map (pack x)

theorem Row.Correct.before_strength {a : Row ℓ} {x : Args ℓ} (h : a.Correct τ₀ τ B g i x)
    (h₁ : 1 ≤ a.mass.eval (env x)) (h₂ : 1 ≤ a.guard.eval (env x)) :
    pass g i x ∧ Valid x.fit τ₀ τ B (point g i x) ∧ (g 1 = true → 0 < x.info.strength) := by
  have hh := (h.guard h₁).mp h₂
  exact ⟨h.mass.mp h₁,hh.1,hh.2.2.1⟩

theorem row_bound (a : Row ℓ) (hm : a.mass.ops ≤ 1 + massOps ℓ + 3)
    (hg : a.guard.ops ≤ guardOps ℓ) (hs : a.strength.ops ≤ strengthOps ℓ n)
    (hq : ∀ j, (a.q j).ops ≤ pointOps ℓ) (hr : ∀ j, (a.r j).ops ≤ pointOps ℓ)
    (hi : a.interaction.ops ≤ pointOps ℓ) (hc : a.cov.ops ≤ covOps ℓ) :
    a.work ≤ rowBound ℓ n := by
  have hu : (∑ j, (charge (a.q j) + charge (a.r j))) ≤
      ℓ * (2 * pointOps ℓ + 2 * pointOps ℓ) := by
    have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      add_le_add ((charge_le _).trans (Nat.mul_le_mul_left 2 (hq j)))
        ((charge_le _).trans (Nat.mul_le_mul_left 2 (hr j)))
    simpa using hh
  unfold Row.work rowBound
  have := charge_le a.mass
  have := charge_le a.guard
  have := charge_le a.strength
  have := charge_le a.interaction
  have := charge_le a.cov
  omega

theorem row_exists [NeZero ℓ] (hn : 0 < n) (hδ : 0 < δ) (hc : Certified ℓ n δ R τ B)
    (τ₀ : ℝ) (g : Given) (i : Index ℓ n) :
    ∃ a : Row ℓ, a.work ≤ rowBound ℓ n ∧
      ∀ x, Domain δ R x → a.Correct τ₀ τ B g i x := by
  have hp : ∀ x, Passed δ R g i x → pass g i x := fun _ hx => hx.2
  obtain ⟨m,hm,hm'⟩ := (gate_mass (P := Domain δ R) hn g i).unpack
  obtain ⟨v,hv,hv'⟩ := (guard_test (R := R) (g := g) (i := i) hn hδ τ₀ τ B).unpack
  obtain ⟨s,hs,hs'⟩ := (strength_test (τ₀ := τ₀) (g := g) (i := i) hn hc).unpack
  choose q hq using point_q hn hp
  choose r hr using point_r hn hp
  obtain ⟨t,ht,ht'⟩ := point_t (P := Passed δ R g i) hn g i
  obtain ⟨u,hu,hu'⟩ := point_cov hn hp (fun _ h => mean_pos hδ h.1.1)
  let a : Row ℓ := ⟨m,v,s,q,r,t,u⟩
  refine ⟨a,row_bound a hm hv hs (fun j => (hq j).1) (fun j => (hr j).1) ht hu,?_⟩
  intro x hx
  have hm₁ : 1 ≤ a.mass.eval (env x) ↔ pass g i x := (hm' x hx).2
  have pass₁ (hmx : 1 ≤ a.mass.eval (env x)) : Passed δ R g i x := ⟨hx,hm₁.mp hmx⟩
  have hv₁ (hmx : 1 ≤ a.mass.eval (env x)) :
      1 ≤ a.guard.eval (env x) ↔ Guard τ₀ τ B g i x := (hv' x (pass₁ hmx)).2
  refine ⟨⟨(hm' x hx).1,?_⟩,hm₁,hv₁,?_⟩
  · intro hm₂
    have hp' := pass₁ hm₂
    refine ⟨(hv' x hp').1,fun hv₂ => ⟨(hs' x ⟨hp',(hv₁ hm₂).mp hv₂⟩).1,fun _ => ?_⟩⟩
    exact ⟨fun j => ((hq j).2 x hp').1,fun j => ((hr j).2 x hp').1,(ht' x hp').1,(hu' x hp').1⟩
  · have he : entry x.fit τ₀ τ B g x.info (x.M * x.s^2) i =
        if pass g i x then
          if Accept n x.fit τ₀ τ B g x.info (x.M * x.s^2) (point g i x) then some (point g i x)
          else none
        else none := rfl
    rw [he,Row.run]
    by_cases hm₂ : 1 ≤ a.mass.eval (env x)
    · have hp' := pass₁ hm₂
      have eqp : a.packet x = pack x (point g i x) :=
        Prod.ext (Prod.ext (funext fun j => ((hq j).2 x hp').2)
          (Prod.ext (funext fun j => ((hr j).2 x hp').2) (ht' x hp').2)) (hu' x hp').2
      rw [ite_eq_left hm₂,ite_eq_left hp'.2]
      by_cases hv₂ : 1 ≤ a.guard.eval (env x)
      · have hvx := (hv₁ hm₂).mp hv₂
        have hsx : 1 ≤ a.strength.eval (env x) ↔ Strength g i x := (hs' x ⟨hp',hvx⟩).2
        by_cases hs₂ : 1 ≤ a.strength.eval (env x) <;>
          simp [hv₂,eqp,accept_iff,hvx,← hsx,hs₂]
      · have hvx := (hv₁ hm₂).not.mp hv₂
        simp [hv₂,accept_iff,hvx]
    · rw [ite_eq_right hm₂,ite_eq_right (hm₁.not.mp hm₂)]
      rfl

end GraphClustering.CandidateNet.Work
end
