module

public import PairChange

/-! Four colours for the product of two graph likelihoods. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {I : Type} [Fintype I] {l m n : ℕ}
variable {τ σ ρ z δ K ω : ℝ}


abbrev Color := Bool × Bool
def bit (i : Bool) : ℝ := if i then 1 else -1
def spin (i : Color) := bit i.1 * bit i.2
def edge (τ : ℝ) (i j : Bool) := 1 + τ*bit i*bit j
def interaction (τ σ : ℝ) (e : Color × Color) :=
  edge τ e.1.1 e.2.1 * edge σ e.1.2 e.2.2
def factor (z : ℝ) (i : Color) := 1 + z*spin i

theorem bit_sq (i : Bool) : bit i ^ 2 = 1 := by cases i <;> norm_num [bit]
theorem abs_bit (i : Bool) : |bit i| = 1 := by cases i <;> simp [bit]
theorem spin_sq (i : Color) : spin i ^ 2 = 1 := by simp [spin,mul_pow,bit_sq]
theorem abs_spin (i : Color) : |spin i| = 1 := by simp [spin,abs_mul,abs_bit]

theorem edge_range (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (i j : Bool) :
    δ ≤ edge τ i j ∧ edge τ i j ≤ 2 := by
  have hh : |τ*bit i*bit j| ≤ 1-δ := by simpa [abs_mul,abs_bit] using ht
  unfold edge
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem factor_range (hd : 0 < δ) (hz : |z| ≤ 1-δ) (i : Color) :
    δ ≤ factor z i ∧ factor z i ≤ 2 := by
  rw [factor,spin,← mul_assoc]
  exact edge_range hd hz _ _

def share (δ : ℝ) := (δ^2/4)/(4/δ^2)

theorem share_pos (hd : 0 < δ) : 0 < share δ := by unfold share; positivity

theorem tilt_pair {a : Color → ℝ} (ha : ∀ i, 0 ≤ a i) (hh : ∑ i, a i = 1)
    (hd : 0 < δ) (ht : |τ| ≤ 1-δ) (hs : |σ| ≤ 1-δ) (hz : |z| ≤ 1-δ) :
    0 < normalizer a (factor z) (interaction τ σ) ∧
    Pairs a (tilted a (factor z) (interaction τ σ)) (share δ) := by
  have h : δ ≤ 1 := by linarith [abs_nonneg τ]
  have hl : δ^2 ≤ 1 := pow_le_one₀ hd.le h
  apply tilting ha hh (by positivity : 0 < δ^2/4)
    (show δ^2/4 ≤ 4/δ^2 by rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg δ])
  intro j
  obtain ⟨ht₁,ht₂⟩ := edge_range hd ht j.1.1 j.2.1
  obtain ⟨hs₁,hs₂⟩ := edge_range hd hs j.1.2 j.2.2
  obtain ⟨hf₁,hf₂⟩ := factor_range hd hz j.1
  obtain ⟨hg₁,hg₂⟩ := factor_range hd hz j.2
  have ha₁ : δ^2 ≤ interaction τ σ j := by unfold interaction; rw [sq]; gcongr; linarith
  have ha₂ : interaction τ σ j ≤ 4 := (mul_le_mul ht₂ hs₂ (hd.le.trans hs₁)
    (by norm_num)).trans_eq (by norm_num)
  have hb₁ : δ^2 ≤ iid (factor z) j := by unfold iid; rw [sq]; gcongr; linarith
  have hb₂ : iid (factor z) j ≤ 4 := (mul_le_mul hf₂ hg₂ (hd.le.trans hg₁)
    (by norm_num)).trans_eq (by norm_num)
  exact ⟨div_le_div₀ ((sq_nonneg δ).trans ha₁) ha₁ ((sq_pos_of_pos hd).trans_le hb₁) hb₂,
    div_le_div₀ (by norm_num) ha₂ (by positivity) hb₁⟩

def moment (a v f : Color → ℝ) := ∑ i, a i/v i * f i

theorem normalize_formula (a v : Color → ℝ) (τ σ : ℝ) :
    normalizer a v (interaction τ σ) =
      moment a v 1 ^ 2 + τ * moment a v (fun i => bit i.1)^2 +
        σ * moment a v (fun i => bit i.2)^2 + τ*σ*moment a v spin^2 := by
  rw [normalizer,Fintype.sum_prod_type]
  simp only [moment,sq,sum_mul_sum]
  simp only [adjusted,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [interaction,iid,edge,spin,Pi.one_apply,div_eq_mul_inv,mul_inv]
  ring

def avg (a f : Color → ℝ) := ∑ i, a i*f i

theorem factor_moment (a f : Color → ℝ) (hz : |z| < 1) :
    moment a (factor z) f = (avg a f - z*avg a (fun i => spin i * f i))/(1-z^2) := by
  have hd : 0 < 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  rw [moment,avg,avg,mul_sum,← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun i _ => ?_
  have hf : 0 < factor z i := (sub_pos.mpr hz).trans_le
    (factor_range (sub_pos.mpr hz) (show |z| ≤ 1-(1-|z|) by linarith) _).1
  have he : 1-z^2 = factor z i * (1-z*spin i) := by
    rw [factor,← sq_sub_sq,mul_pow,spin_sq]
    ring
  field_simp
  rw [he]; ring

end GraphClustering.PairCount
end
