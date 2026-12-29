module

public import ProbeSpike

/-! Identities for the shifted products at successive histories. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Probe

variable {n p i : ℕ}
variable (a : Spike n p) (K : Op n) (i : ℕ) (s z : Hist n p)


def align := ⟪a.t,Q s i⟫
def spent := ∑ k ∈ range (i+1), align a k s ^ 2
def hit := ⟪a.s,W z i⟫
def gain := a.rate (compK K i s)
def drift := align a i s ^ 2 * gain a K i s
def raw := vec i s K (A z i)
def colNoise := raw K i s z - (a.left * align a i s) • compK K i s a.s
def rowNoise := B z i - (a.right * hit a i z) • rightP i s a.t
def removed := a.s - leftP i s a.s
def cross := ⟪removed a i s,K (colNoise a K i s z)⟫

def spikeDraw (x : E n) (y : E p) := draw K a.mat i s x y

theorem spike_a (x : E n) (y : E p) :
    A (spikeDraw a K i s x y) i =
    leftP i s (gnoise x + (a.left*align a i s) • a.s) := by
  rw [spikeDraw,draw_a,act,smul_add,mat_left]
  rfl

theorem spike_v (x : E n) (y : E p) :
    raw K i s (spikeDraw a K i s x y) =
      compK K i s (gnoise x) + (a.left*align a i s) • compK K i s a.s := by
  rw [raw,spike_a,vec,map_add,map_add,map_add,map_smul,map_smul,map_smul]
  rfl

theorem spike_colNoise (x : E n) (y : E p) :
    colNoise a K i s (spikeDraw a K i s x y) = compK K i s (gnoise x) := by
  rw [colNoise,spike_v,add_sub_cancel_right]

theorem spike_w (x : E n) (y : E p) :
    W (spikeDraw a K i s x y) i =
      normalize i (W s) (raw K i s (spikeDraw a K i s x y)) := by
  simp only [spikeDraw,W,draw,row,column,raw,A,turn,Function.update_self]

theorem spike_w_column (x : E n) (y : E p) :
    W (spikeDraw a K i s x y) i = W (column K a.mat i s x) i := rfl

theorem spike_b (x : E n) (y : E p) :
    B (spikeDraw a K i s x y) i =
      rightP i s (gnoise y) +
      (a.right*hit a i (spikeDraw a K i s x y)) • rightP i s a.t := by
  have he : ∀ z : Hist n p, B (row a.mat i z y) i =
      respond i z (y + adjoint a.mat (W z i)) := by
    intro z
    simp [B,row]
  rw [spikeDraw,draw,he,respond,smul_add,mat_right,map_add,map_smul,gnoise,map_smul,map_smul]
  rfl

theorem spike_rowNoise (x : E n) (y : E p) :
    rowNoise a i s (spikeDraw a K i s x y) = rightP i s (gnoise y) := by
  rw [rowNoise,spike_b,add_sub_cancel_right]

theorem spike_q (x : E n) (y : E p) :
    Q (spikeDraw a K i s x y) (i+1) =
      normalize (i+1) (Q s) (B (spikeDraw a K i s x y) i) := by
  simp only [spikeDraw,Q,draw,row,column,B,advance,Function.update_self]

theorem proj_form (u : E n) :
    ⟪leftP i s u,K (leftP i s u)⟫ = ⟪u,compK K i s u⟫ := cut_symm i _ u _

theorem spike_score (hn : 0 < n) (hp : 0 < p) (hK : Sym K) (x : E n) (y : E p) :
    score K i s (spikeDraw a K i s x y) - drift a K i s =
      ratio n p * centered (compK K i s)
        ((2*a.left*align a i s) • compK K i s a.s) x := by
  have hF : Sym (compK K i s) := squeeze_sym hK _ _
  rw [score,spike_a,proj_form,drift,gain,Spike.rate,← left_ratio a hn hp,centered]
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right]
  rw [← sym_inner hF a.s, real_inner_comm (compK K i s a.s) (gnoise x)]
  ring

theorem spent_eq (hs : Ready i s) (ht : ‖a.t‖ = 1) :
    ‖rightP i s a.t‖^2 = 1 - spent a i s := by
  rw [rightP,hs.2.energy,ht,one_pow]
  simp only [spent,align,real_inner_comm a.t]

theorem spent_inner (hs : Ready i s) (ht : ‖a.t‖ = 1) :
    ⟪a.t,rightP i s a.t⟫ = 1 - spent a i s := by
  rw [← spent_eq a i s hs ht,← real_inner_self_eq_norm_sq,rightP,cut_symm,hs.2.proj]

theorem spent_nonneg : 0 ≤ spent a i s := sum_nonneg fun _ _ => sq_nonneg _

end GraphClustering.Probe
end
