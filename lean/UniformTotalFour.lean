module

public import UniformTotal
public import UniformTotalModel
public import UniformDesignTheorem4

/-! The replicated estimator at every input size. A fixed initial
segment has deterministic output. The arc bound and the sharp limit
are for this same rule. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Filter Real MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace GraphClustering.UniformTotal
open Inference GraphSample UniformLayout UniformDesign
open GraphRandom (SeedBits)
open Replicate

variable {ℓ m n p k N : ℕ} {B₂ : ℝ} {g : Cube.Given}

def four [NeZero ℓ] [NeZero m] (v : Constants) (t : Lists.Tuning) (g : Cube.Given)
    (N k : ℕ) (B₂ : ℝ) (h : N ≤ n → Ready n k B₂)
    (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (w : SeedBits m n B₂ k) :
    Result ℝ :=
  branch N n 0 fun he =>
    Four.evaluate v (Four.code (ℓ := ℓ) v g m p (h he)) a Y w.1 w.2 k t

theorem arc (F : Classes ℓ) (g : Cube.Given) (f : GraphSample.Rule m)
    (z : ∀ a n p, (f a n p).seed) (N : ℕ) (hf : GraphSample.ArcBound F g f) :
    GraphSample.ArcBound F g (rule N f z) := by
  intro b hb A hA levels hl α hα hα'
  refine le_trans ?_ (hf b hb A hA levels hl α hα hα')
  refine limsup_le_limsup ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (risk_eq F g f z hn b _ _).le

/-- The arithmetic bound has no exceptional dimensions. One program
and one statistical rule apply throughout the recovery window. -/
theorem theorem4_first (F : Classes ℓ) (hm : m = 2 * Cube.dimension ℓ g) :
    letI : NeZero ℓ := ⟨by have := F.size; omega⟩
    letI : NeZero m := ⟨by rw [hm]; exact (minimum_pos F g).ne'⟩
    ∃ (B₁ B₂ : ℝ) (S : CandidateNet.Setup F B₁) (k N : ℕ)
        (v : Constants) (t : Lists.Tuning) (A d : ℕ),
      let f := rule N (GraphRandom.rule S B₂ g k (m := m))
        (fun _ n _ => (default : SeedBits m n B₂ k))
      ProbabilityLaws F f ∧
      (∀ n : ℕ, ∃ h : N ≤ n → Ready n k B₂, ∀ (p : ℕ)
        (a : CandidateNet.Info) (Y : GraphSample.Data m n p) (w : SeedBits m n B₂ k),
          let r := four (ℓ := ℓ) v t g N k B₂ h a Y w
          r.safe ∧ r.value = (f a n p).output (Y,w) ∧ r.work ≤ A*(n+p+1)^d) ∧
      GraphSample.ArcBound F g f ∧
      ∀ b : ℝ, 1 ≤ b → ∀ ps : ℕ → ℕ, (∀ᶠ n in atTop, Probe.Side n (ps n) b) →
      ∀ levels : ℕ → ℝ, Tendsto levels atTop (𝓝 1) → (∀ᶠ n in atTop, levels n ≤ 1) →
      ∀ α : ℝ, 0 < α → α < 1 →
        Tendsto (fun n => tail F g m n (ps n) (levels n) (exp (-α * clock (levels n) n)))
          atTop (𝓝 (ENNReal.ofReal (2 / π * arcsin √α))) ∧
        Tendsto (fun n => fixedRisk F g f n (ps n) (levels n) (exp (-α * clock (levels n) n)))
          atTop (𝓝 (ENNReal.ofReal (2 / π * arcsin √α))) := by
  let _ : NeZero ℓ := ⟨by have := F.size; omega⟩
  let _ : NeZero m := ⟨by rw [hm]; exact (minimum_pos F g).ne'⟩
  obtain ⟨B₁,B₂,S,k,v,t,⟨A,d,h⟩,hf,_⟩ := UniformDesign.theorem4_first F hm
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let f := GraphRandom.rule S B₂ g k (m := m)
  let z := fun (_ : CandidateNet.Info) (n _p : ℕ) => (default : SeedBits m n B₂ k)
  have ha := arc F g f z N hf
  refine ⟨B₁,B₂,S,k,N,v,t,2*N+11+A,d+1,probability_laws F _,?_,ha,?_⟩
  · intro n
    let h' : N ≤ n → Ready n k B₂ := fun e => (hN n e).choose
    refine ⟨h',fun p a Y w => ?_⟩
    unfold four
    apply bound N n p d _ _ ((f a n p).output (Y,w))
    exact fun e => (hN n e).choose_spec p a Y w
  exact fun b hb _ hp levels hl hu α hα hα' => attains F hm hb hl hu hα hα' hp
    (ha b hb 1 one_pos levels (below_window hl hu) α hα hα')

end GraphClustering.UniformTotal
end
