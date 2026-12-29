module

public import ProbePair

/-! Quantitative conditions for the stopped recursion. These are derived from
the original assumptions by selecting the constants in order. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}


/-- L and G depend only on the original uniform bound. D controls clipping. -/
structure Regime (n p : ℕ) where
  a : Spike n p
  K : Op n
  σ : ℝ
  L : ℝ
  G : ℝ
  D : ℝ
  ε : ℝ
  κ : ℝ
  r : ℝ
  ξ : ℝ
  m : ℕ
  mn : 0 < m
  nbig : m < n
  pbig : m < p
  aspect : (n:ℝ) ≤ L*p
  reverse : (p:ℝ) ≤ L*n
  unit : ‖a.t‖ = 1
  sig : σ ∈ Set.Icc (0:ℝ) 2
  Lbig : 10 ≤ L
  Gbig : 10 * L^3 ≤ G
  Dbig : 1 ≤ D
  epos : 0 < ε
  esmall : ε ≤ 1/4
  kpos : 0 < κ
  ksmall : κ ≤ ε
  kproj : 2*D*G*√κ ≤ L/2
  kgain : 20*L*G^3*κ ≤ ε/2
  rpos : 0 < r
  rsmall : r ≤ 1
  rscale : r*D*L ≤ 1/4
  rshift : 6*L^2*D*√r ≤ 1
  rmean : 64*L^2*G^2*r ≤ ε
  xpos : 0 < ξ
  xsmall : ξ ≤ 1
  horizon : 32*L^2*D^2*m ≤ κ*n*r^2
  total : m*r*ξ^2 ≤ κ
  sSize : ‖a.s‖ ≤ L/2
  left : |a.left| ≤ L
  right : |a.right| ≤ L
  alpha : a.α^2 ≤ L
  symm : Sym K
  op : ‖K‖ ≤ (√r/D)⁻¹
  slope : |a.rate K - σ| ≤ ε*r/2
  act : ‖K a.s‖ ≤ L/2
  act₂ : ‖(K^2) a.s‖ ≤ L/2
  fourth : tr (K^4) ≤ L*n
  second : tr (K^2) ≤ 2*n
  trace : ∀ i < m, ∀ w : ℕ → E n, Frame i w →
    |tr (squeeze K i w ^ 2)/n - 1| ≤ ε*r/4

variable (d : Regime n p)

def trial (e : Start p) : Trial n p := ⟨d.K,d.a.mat,e⟩

include d in
theorem Regime.npos : 0 < n := d.mn.trans d.nbig
include d in
theorem Regime.ppos : 0 < p := d.mn.trans d.pbig
theorem Regime.Lpos : 0 < d.L := by linarith [d.Lbig]
theorem Regime.Lone : 1 ≤ d.L := by linarith [d.Lbig]
theorem Regime.Dpos : 0 < d.D := by linarith [d.Dbig]
theorem Regime.Gone : 1 ≤ d.G := (one_le_mul_of_one_le_of_one_le (by norm_num)
  (one_le_pow₀ d.Lone)).trans d.Gbig
theorem Regime.Gpos : 0 < d.G := zero_lt_one.trans_le d.Gone
theorem Regime.rerr : d.ε*d.r ≤ 1/4 := by
  exact (mul_le_of_le_one_right d.epos.le d.rsmall).trans d.esmall
theorem Regime.kr : d.κ*d.r ≤ 1/4 := (mul_le_mul_of_nonneg_right d.ksmall d.rpos.le).trans d.rerr
theorem Regime.ratio : ratio n p ≤ d.L := ratio_le d.Lone d.npos d.ppos d.aspect
theorem Regime.gamma : d.G ≥ 4*d.L^3 := by linarith [d.Gbig, pow_pos d.Lpos 3]

/-- The primary rule evaluated at the beginning of the step. -/
def Below (i : ℕ) (s : Hist n p) :=
  |align d.a i s| ≤ 3*d.r ∧ spent d.a i s ≤ d.κ*d.r

structure Active (i : ℕ) (s : Hist n p) : Prop where
  primary : Below d i s
  first : ‖d.K (leftP i s d.a.s)‖ ≤ d.L
  next : ‖d.K (leftP i s (d.K d.a.s))‖ ≤ d.L
  close : |gain d.a d.K i s - d.σ| ≤ d.ε*d.r

theorem Active.fs {d : Regime n p} {s : Hist n p} (h : Active d i s) (hs : Ready i s) :
    ‖compK d.K i s d.a.s‖ ≤ d.L := (hs.1.contract _).trans h.first

theorem Active.fks {d : Regime n p} {s : Hist n p} (h : Active d i s) (hs : Ready i s) :
    ‖compK d.K i s (d.K d.a.s)‖ ≤ d.L := (hs.1.contract _).trans h.next

theorem Active.krem {d : Regime n p} {s : Hist n p} (h : Active d i s) :
    ‖d.K (removed d.a i s)‖ ≤ 2 * d.L := by
  rw [removed,map_sub]
  exact (norm_sub_le _ _).trans (by linarith [d.act,h.first,d.Lpos])

end GraphClustering.Probe
end
