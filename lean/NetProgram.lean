module

public import NetPreprocess
public import UniformSweep

/-! Composition of the arithmetic degree fit and all candidate lists with covariance outputs. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube GraphClustering.Replicate GraphClustering.Cycle GraphClustering.Inference
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}

variable {n : ℕ} {M D : ℝ} {P : Population ℓ}
variable {B₀ l : ℝ}
variable {F : Classes ℓ} {j : ℕ} {p : Info} {levels : ℕ → ℝ} {A : ℝ}


def totalCost (F : Classes ℓ) := preCost F + (Work.coefficient ℓ + 13)

def Setup.input (S : Setup F B) (a : Pre ℓ n) (d : Fin n → ℝ) (p : Info) :
    Work.Args ℓ := ⟨a.output F d,p,S.radius,S.separation,1⟩

def Setup.computable (S : Setup F B) (n : ℕ) :=
  ∃ a : Pre ℓ n, ∀ g : Given, ∃ m : Work.Machine ℓ, ∀ (x : Graph n) (p : Info),
    let d := degreeInput x
    let y := S.input a d p
    let k := searchHorizon n
    a.Safe F d ∧ a.output F d = fit F x ∧ m.sweepSafe k y ∧
    a.ops + m.sweepWork k y ≤ totalCost F * (n+1)^bound ℓ ∧
    m.sweep k y = Work.canonicalSweep n (F.weak/2) F.strong B g k
      ⟨fit F x,p,S.radius,S.separation,1⟩ ∧
    ∀ j < k, ∃ xs, (m.sweep k y)[j]? = some xs ∧ (xs.map Prod.fst).Nodup ∧
      ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ xs ↔
        e ∈ S.net n (fit F x) g p (j+1) ∧ v = Degree.covariance (fit F x) e

theorem Setup.program (S : Setup F B) : ∀ᶠ n in atTop, S.computable n := by
  filter_upwards [eventually_gt_atTop 0,
    Work.all_scales ℓ (half_pos F.positive) (F.R+1) F.strong_lt S.upper] with n hn hu
  obtain ⟨a,ha,hm⟩ := preprocess F hn
  refine ⟨a,?_⟩
  intro g
  obtain ⟨m,hi,h⟩ := hu (F.weak/2) g
  refine ⟨m,?_⟩
  intro x p d y k
  obtain ⟨hs,he⟩ := hm x
  have hfit : InBox (F.δ/2) (F.R+1) (a.output F d) := he.symm ▸ fit_box F hn x
  obtain ⟨hp,hc,_,hj⟩ := h (a.output F d) p S.radius S.separation k hfit S.diameter le_rfl
  refine ⟨hs,he,hp,?_,?_,?_⟩
  · rw [totalCost,Nat.add_mul]
    exact add_le_add ha (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by omega) (le_max_right _ _))))
  · have hy : Work.Domain (F.δ/2) (F.R+1) y := ⟨hfit,zero_lt_one,S.diameter⟩
    rw [hi.canonical_sweep hy]
    have he' : a.output F d = fit F x := he
    dsimp only [y, Setup.input]
    rw [he']
  intro j hle
  obtain ⟨xs,hxs,hd,hh⟩ := hj j hle
  refine ⟨xs,hxs,hd,?_⟩
  intro e v
  have he' : a.output F d = fit F x := he
  rw [← he',Setup.net,spacing,← one_div]
  exact hh _ _

end GraphClustering.CandidateNet
end
