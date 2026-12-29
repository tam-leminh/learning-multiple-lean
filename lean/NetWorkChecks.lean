module

public import NetWorkInputs

/-! Guards for admissibility, supplied parameters, and the final strength calculation. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ n : ℕ} {δ R τ₀ τ B : ℝ} {g : Given} {i : Index ℓ n}


def coordOps (ℓ : ℕ) := ℓ * (7 * pointOps ℓ + 25) + 1

def validOps (ℓ : ℕ) := coordOps ℓ + 3*sumOps ℓ + 8*pointOps ℓ + cgOps ℓ + 64

def guardOps (ℓ : ℕ) := validOps ℓ + 2*pointOps ℓ + 3*sumOps ℓ + 70

def approxOps (ℓ n : ℕ) := 1280*(ℓ+1)^2*(n+1)^9*(pointOps ℓ + 1)

def strengthOps (ℓ n : ℕ) := 3*approxOps ℓ n + 64

def CoordBounds (e : Triple ℓ) (j : Fin ℓ) :=
  0 ≤ e.1 j ∧ e.1 j ≤ 4 ∧ 0 ≤ e.2.1 j ∧ e.2.1 j ≤ 2 ∧ e.2.1 j ^ 2 ≤ e.1 j

theorem coordinate_test (hn : 0 < n) :
    Tests env (Passed δ R g i) (fun x => ∀ j, CoordBounds (point g i x) j) (coordOps ℓ) := by
  refine Tests.all_fin _ ?_
  intro j
  have hp : ∀ x, Passed δ R g i x → pass g i x := fun x hx => hx.2
  have hq := point_q hn hp j
  have hr := point_r hn hp j
  exact (((literal 0).le hq).and ((hq.le (literal 4)).and (((literal 0).le hr).and
    ((hr.le (literal 2)).and (hr.sq.le hq))))).mono (by omega)

theorem valid_iff (τ₀ τ B : ℝ) (η : Param ℓ) (e : Triple ℓ) :
    Valid η τ₀ τ B e ↔ (∀ j, CoordBounds e j) ∧ massQ η e = 1 ∧
      1/8 ≤ root η e ∧ |e.2.2| ≤ τ ∧ cg η * e.2.2 ^ 2 ≤ B ∧ τ₀ ≤ |e.2.2| := by
  constructor
  · intro h
    exact ⟨fun j => ⟨h.q_nonneg j,h.q_le j,h.r_nonneg j,h.r_le j,h.r_sq_le j⟩,
      h.total,h.avg_min,h.abs_le,h.subcritical,h.low⟩
  · rintro ⟨h,h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨⟨fun j => (h j).1,fun j => (h j).2.1,fun j => (h j).2.2.1,
      fun j => (h j).2.2.2.1,fun j => (h j).2.2.2.2,h₁,h₂,h₃,h₄⟩,h₅⟩

theorem valid_test [NeZero ℓ] (hn : 0 < n) (hδ : 0 < δ) (τ₀ τ B : ℝ) :
    Tests env (Passed δ R g i) (fun x => Valid x.fit τ₀ τ B (point g i x)) (validOps ℓ) := by
  have hp : ∀ x, Passed δ R g i x → pass g i x := fun _ hx => hx.2
  have hcg := eval_cg (P := Passed δ R g i) (fun _ h => mean_pos hδ h.1.1)
  have ht := point_t (P := Passed δ R g i) hn g i
  have h₁ := (point_mass hn hp).eq (literal 1)
  have h₂ := (literal (1/8)).le (point_root hn hp)
  have h₃ := ht.abs.le (literal τ)
  have h₄ := (hcg.mul ht.sq).le (literal B)
  have h₅ := (literal τ₀).le ht.abs
  have h := (coordinate_test hn).and (h₁.and (h₂.and (h₃.and (h₄.and h₅))))
  exact (h.mono (by unfold validOps; omega)).congr fun _ _ => (valid_iff ..).symm

def Guard (τ₀ τ B : ℝ) (g : Given) (i : Index ℓ n) (x : Args ℓ) :=
  Valid x.fit τ₀ τ B (point g i x) ∧
  (g 0 = true → (point g i x).2.2 = x.info.interaction) ∧
  (g 1 = true → 0 < x.info.strength) ∧
  (g 2 = true → |root x.fit (point g i x) - x.info.moment| ≤ x.M * x.s^2)

def Ready (δ R τ₀ τ B : ℝ) (g : Given) (i : Index ℓ n) (x : Args ℓ) :=
  Passed δ R g i x ∧ Guard τ₀ τ B g i x

def Strength (g : Given) (i : Index ℓ n) (x : Args ℓ) :=
  g 1 = true → |approx n x.fit (point g i x) - 1 / x.info.strength^2| ≤ x.M * x.s^2

theorem accept_iff (x : Args ℓ) :
    Accept n x.fit τ₀ τ B g x.info (x.M * x.s^2) (point g i x) ↔
      Guard τ₀ τ B g i x ∧ Strength g i x := by
  constructor
  · intro h
    exact ⟨⟨h.valid,h.interaction,fun hg => (h.strength hg).1,h.moment⟩,fun hg => (h.strength hg).2⟩
  · rintro ⟨⟨hv,hi,hs,hm⟩,ht⟩
    exact ⟨hv,hi,fun hg => ⟨hs hg,ht hg⟩,hm⟩

theorem guard_test [NeZero ℓ] (hn : 0 < n) (hδ : 0 < δ) (τ₀ τ B : ℝ) :
    Tests env (Passed δ R g i) (Guard τ₀ τ B g i) (guardOps ℓ) := by
  have hp : ∀ x, Passed δ R g i x → pass g i x := fun _ hx => hx.2
  have ht := point_t (P := Passed δ R g i) hn g i
  have hv := valid_test (R := R) (g := g) (i := i) hn hδ τ₀ τ B
  have h₀ := (ht.eq (Scalar.read env .interaction)).conditional (by omega) (g 0)
  have h₁ := ((literal (P := Passed δ R g i) 0).lt (Scalar.read env .strength)).conditional
    (by omega) (g 1)
  have h₂ := (((point_root hn hp).sub (Scalar.read env .moment)).abs.le eval_slack).conditional
    (by omega) (g 2)
  exact (hv.and (h₀.and (h₁.and h₂))).mono (by unfold guardOps; omega)

def Certified (ℓ n : ℕ) (δ R τ B : ℝ) :=
  ∃ t : Expr (Slot ℓ), t.ops ≤ 1280*(ℓ+1)^2*(n+1)^9 ∧
    ∀ (η : Param ℓ) (e : Triple ℓ), InBox δ R η → Admissible η τ B e →
      t.safe (input (η,e)) ∧ t.eval (input (η,e)) = approx n η e

theorem certified (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ) (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n : ℕ in atTop, Certified ℓ n δ R τ B := by
  filter_upwards [approx_certificate ℓ hδ R hτ hB] with n hn
  obtain ⟨t,_,ht,he⟩ := hn
  exact ⟨t,ht,fun η e hη h => ⟨(he η e hη h).1,(he η e hη h).2.1⟩⟩

theorem approximation (hn : 0 < n) (hc : Certified ℓ n δ R τ B) :
    Scalar env (Ready δ R τ₀ τ B g i) (fun x => approx n x.fit (point g i x)) (approxOps ℓ n) := by
  obtain ⟨t,ht,he⟩ := hc
  refine Scalar.substitute (σ := fun x => input (x.fit, point g i x)) t ht ?_ ?_
  · exact fun _ hx => he _ _ hx.1.1.1 hx.2.1.toAdmissible
  exact point_input hn fun _ hx => hx.1.2

theorem strength_test (hn : 0 < n) (hc : Certified ℓ n δ R τ B) :
    Tests env (Ready δ R τ₀ τ B g i) (Strength g i) (strengthOps ℓ n) := by
  by_cases hg : g 1 = true
  · have hp : ∀ x, Ready δ R τ₀ τ B g i x → 0 < x.info.strength^2 :=
      fun _ hx => sq_pos_of_pos (hx.2.2.2.1 hg)
    have hs := (literal 1).div (Scalar.read env .strength).sq hp
    have h := (((approximation hn hc).sub hs).abs.le eval_slack)
    exact (h.mono (by unfold strengthOps; omega)).congr fun _ _ => by simp [Strength,hg,env]
  · exact ((Tests.always env).mono (by unfold strengthOps; omega)).congr fun _ _ =>
      by simp [Strength,hg]

end GraphClustering.CandidateNet.Work
end
