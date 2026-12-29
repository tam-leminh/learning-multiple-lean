module

public import TrialBound

/-! Class constants for the noisy search, selected before the logarithmic sample size. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {B r : ℝ}

def lowerVar (B : ℝ) := 1/(2*cap B)

/-- All constants are class dependent. The analysis uses u for the
remainder tolerance and ψ for the exponential moment. -/
structure Config (B : ℝ) where
  t : Tuning B (1/100)
  β : ℝ
  b : ℝ
  u : ℝ
  ψ : ℝ
  c : ℝ
  hβ : 0 < β
  hβ₁ : β ≤ 1
  hβ₂ : β ≤ t.β
  hβ₃ : β ≤ t.κ
  loss : 3*varCap (cap B)*β ≤ t.κ/16
  hb : 0 < b
  small : b ≤ 1/4
  budget : b^2 ≤ t.κ/16
  growth : b^2 ≤ lowerVar B*β/8
  hu : 0 < u
  hu₁ : u^2 ≤ lowerVar B
  hu₂ : u^2 ≤ 1
  hψ : 0 < ψ
  smallψ : ψ * varCap (cap B) ≤ 1/100
  hc : 0 < c
  slope : c ≤ ψ*b^2/1000
  noise : c ≤ b^2/(256*varCap (cap B))
  charge : c ≤ probRate (cap B) t.D t.ε t.κ*u^2
  energy : c ≤ energyRate (cap B) (b^2/80)/20
  radial : c ≤ 1/(64*B)
  linear : c ≤ b^2/(6400*B)

def Config.params (a : Config B) : Params := ⟨a.t.D,a.β,a.b⟩

theorem config_exists (hB : 2 ≤ B) : Nonempty (Config B) := by
  obtain ⟨t,_,hp,hen,_,_⟩ := lemma26 hB (by norm_num : (0:ℝ) < 1/100) (by norm_num)
  have hB' : 0 < B := by linarith
  have hL := t.cpos
  have hv : 0 < lowerVar B := by unfold lowerVar; positivity
  have hV : 0 < varCap (cap B) := by unfold varCap; positivity
  have ht := t.kpos
  have ht' := t.bpos
  let β := min 1 (min t.β (min t.κ (t.κ/(48*varCap (cap B)))))
  have hβ : 0 < β := by unfold β; positivity
  have hh : β ≤ min 1 (min t.β (min t.κ (t.κ/(48*varCap (cap B))))) := le_rfl
  simp only [le_min_iff] at hh
  have hl : 3*varCap (cap B)*β ≤ t.κ/16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 48*varCap (cap B))).mp hh.2.2.2
    linarith
  let b := √(min (1/16) (min (t.κ/16) (lowerVar B*β/8)))
  have hb : 0 < b := by unfold b; positivity
  have hb' : b^2 ≤ min (1/16) (min (t.κ/16) (lowerVar B*β/8)) :=
    (Real.sq_sqrt (by positivity)).le
  simp only [le_min_iff] at hb'
  let u := √(min 1 (lowerVar B))
  have hu : 0 < u := by unfold u; positivity
  have hu' : u^2 = min 1 (lowerVar B) := Real.sq_sqrt (by positivity)
  let ψ := 1/100/varCap (cap B)
  have hψ : 0 < ψ := by unfold ψ; positivity
  have hψ' : ψ*varCap (cap B) ≤ 1/100 := (le_div_iff₀ hV).mp le_rfl
  have he := hen (b^2/80) (by positivity)
  let c := min (ψ*b^2/1000) (min (b^2/(256*varCap (cap B)))
    (min (probRate (cap B) t.D t.ε t.κ*u^2) (min (energyRate (cap B) (b^2/80)/20)
      (min (1/(64*B)) (b^2/(6400*B))))))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c ≤ min (ψ*b^2/1000) (min (b^2/(256*varCap (cap B)))
    (min (probRate (cap B) t.D t.ε t.κ*u^2) (min (energyRate (cap B) (b^2/80)/20)
      (min (1/(64*B)) (b^2/(6400*B)))))) := le_rfl
  simp only [le_min_iff] at hc'
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hc'
  exact ⟨⟨t,β,b,u,ψ,c,hβ,hh.1,hh.2.1,hh.2.2.1,hl,hb,by nlinarith [hb'.1],hb'.2.1,
    hb'.2.2,hu,hu'.le.trans (min_le_right _ _),hu'.le.trans (min_le_left _ _),hψ,hψ',hc,
    h₁,h₂,h₃,h₄,h₅,h₆⟩⟩

def Config.threshold (a : Config B) :=
  max (2/a.β) (max (6000*varCap (cap B)/a.b^2) (a.u^2/a.b^2))

def Config.tolerance (a : Config B) (n : ℕ) (r : ℝ) := a.u / √(n*r^3)

theorem width_bounds (hr : 0 < r) (hr' : r ≤ 1/20) :
    0 < width r ∧ (width r:ℝ)*r ≤ 1/10 ∧ 1/20 ≤ (width r:ℝ)*r := by
  have hl : (width r:ℝ) ≤ 1/(10*r) := Nat.floor_le (by positivity)
  have hu : 1/(10*r) < (width r:ℝ) + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ (by positivity)] at hl
  rw [div_lt_iff₀ (by positivity)] at hu
  have hw : 1/20 ≤ (width r:ℝ)*r := by linarith
  refine ⟨?_,by linarith,hw⟩
  by_contra! h
  rw [show width r = 0 by omega] at hw
  norm_num at hw

structure Window (a : Config B) (n : ℕ) (r : ℝ) : Prop where
  pos : 0 < r
  small : r ≤ min a.t.r₀ (1/20)
  large : a.threshold ≤ n*r^3
  upper : n*r^4 ≤ 1

variable {a : Config B}

theorem Window.npos (h : Window a n r) : 0 < n := by
  have hβ := a.hβ
  have hh : 0 < (n:ℝ)*r^3 :=
    lt_of_lt_of_le (by positivity : 0 < 2/a.β) ((le_max_left _ _).trans h.large)
  by_contra! hn
  simp [show n = 0 by omega] at hh

theorem Window.bounds (h : Window a n r) :
    0 < steps a.params n r ∧
    a.β*n*r^2/2 ≤ steps a.params n r ∧ (steps a.params n r:ℝ) ≤ a.β*n*r^2 := by
  have hβ := a.hβ
  have hr := h.pos
  have hr' := h.small.trans (min_le_right _ _)
  have h₁ : 2 ≤ a.β*n*r^3 := by
    have hh : 2/a.β ≤ n*r^3 := (le_max_left _ _).trans h.large
    rw [div_le_iff₀ hβ] at hh
    linarith
  have h₂ : 2 ≤ a.β*n*r^2 := by
    have hu : r^3 ≤ r^2 := by
      linarith only [mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith) (sq_nonneg r)]
    exact h₁.trans (mul_le_mul_of_nonneg_left hu (by positivity))
  have hl : a.β*n*r^2 < (steps a.params n r:ℝ)+1 := Nat.lt_floor_add_one _
  have hu : (steps a.params n r:ℝ) ≤ a.β*n*r^2 := Nat.floor_le (show 0 ≤ a.β*n*r^2 by positivity)
  refine ⟨?_,by linarith,hu⟩
  exact_mod_cast (by linarith : (0:ℝ) < steps a.params n r)

theorem Window.tol (h : Window a n r) :
    0 < a.tolerance n r ∧ a.tolerance n r ≤ a.b ∧
      (a.tolerance n r)^2 * ((n:ℝ)*r^3) = a.u^2 := by
  have hr := h.pos
  have hn : (0:ℝ) < n := by exact_mod_cast h.npos
  have hu := a.hu
  have hb := a.hb
  have ht : 0 < (n:ℝ)*r^3 := by positivity
  have hx : (a.tolerance n r)^2 * ((n:ℝ)*r^3) = a.u^2 := by
    rw [Config.tolerance, div_pow,Real.sq_sqrt ht.le,div_mul_cancel₀ _ ht.ne']
  refine ⟨by unfold Config.tolerance; positivity,?_,hx⟩
  have hl : a.u^2/a.b^2 ≤ n*r^3 :=
    (le_max_right _ _).trans ((le_max_right _ _).trans h.large)
  refine le_of_sq_le_sq ?_ hb.le
  apply le_of_mul_le_mul_right _ ht
  rw [hx,mul_comm]
  exact (div_le_iff₀ (pow_pos hb 2)).mp hl

theorem Window.scaled (h : Window a n r) :
    Scale a.t n (steps a.params n r) r (a.tolerance n r) := by
  obtain ⟨hp,_,hm⟩ := h.bounds
  obtain ⟨hx,hx',hu⟩ := h.tol
  refine ⟨h.pos,h.small.trans (min_le_left _ _),hp,hm.trans ?_,hx,
    hx'.trans (by linarith [a.small]),?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a.hβ₂ (by positivity))
      (by positivity)
  have hr := h.pos
  have hh := mul_le_mul_of_nonneg_right hm (show 0 ≤ r*(a.tolerance n r)^2 by positivity)
  linarith only [hh,congrArg (fun z => a.β*z) hu,
    mul_le_of_le_one_right a.hβ.le a.hu₂,a.hβ₃]

end GraphClustering.TrialSearch
end
