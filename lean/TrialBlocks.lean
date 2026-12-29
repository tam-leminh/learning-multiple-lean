module

public import TrialPrefix

/-! A crossing is visible in a preceding complete block. The block tests only inspect observed queries. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {d : Regime n p} {e : Start p} {z : Sample n p} {b r : ℝ} {j m : ℕ}

def Mild (d : Regime n p) (e : Start p) (z : Sample n p) (b : ℝ) : Prop :=
  ∀ j i, j ≤ i → i ≤ d.m → i ≤ j + 2*width d.r →
    |∑ k ∈ Ico j i, noiseAt d e k z| < b*d.r/8

def Accurate (d : Regime n p) (e : Start p) (z : Sample n p) (b : ℝ) : Prop :=
  ∀ j ∈ range (d.m / width d.r), ¬ EnergyMiss d e (block d.r j) (b^2/80) z

def Success (d : Regime n p) (z : Sample n p) (b : ℝ) : Prop :=
  ∃ j ∈ range (d.m / width d.r), width d.r * b^2 * d.r^2 / 10 < statisticAt d (block d.r j) z

theorem block_card (r : ℝ) (j : ℕ) : (block r j).card = width r := by
  rw [block,Nat.card_Ico,add_mul,one_mul,Nat.add_sub_cancel_left]

theorem block_valid (hj : j ∈ range (m / width r)) : block r j ⊆ range m := by
  have hk := Nat.mul_le_mul_right (width r) (show j+1 ≤ m / width r from mem_range.mp hj)
  intro k h
  exact mem_range.mpr ((mem_Ico.mp h).2.trans_le (hk.trans (Nat.div_mul_le_self _ _)))

theorem preceding (hw : 0 < width r) (hi : i ≤ m) (hwi : 2*width r < i) :
    ∃ j ∈ range (m / width r), ∀ k ∈ block r j, k < i ∧ i ≤ k + 2*width r := by
  let w := width r
  let l := i/w
  have h₁ : 1 ≤ l := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have h₂ : l ≤ m / w := Nat.div_le_div_right hi
  have h₃ : l*w ≤ i := Nat.div_mul_le_self _ _
  have h₄ : i < l*w+w := by
    have hd := Nat.div_add_mod i w
    have hr := Nat.mod_lt i (show 0 < w from hw)
    unfold l
    rw [Nat.mul_comm]
    omega
  refine ⟨l-1,mem_range.mpr (show l-1 < m/w by omega),?_⟩
  intro k hk
  change k ∈ Ico ((l-1)*w) ((l-1+1)*w) at hk
  rw [Nat.sub_add_cancel h₁,Nat.sub_mul,one_mul] at hk
  obtain ⟨hl,hr⟩ := mem_Ico.mp hk
  change k < i ∧ i ≤ k + 2*w
  omega

theorem one_drift (h : Calibrated d b) (hn : near d.r d.σ)
    (hr : Recursion d e (1/100) z) (hi : i < d.m) (ha : ∀ k ≤ i, Interior d e z b k) :
    |alignAt d e (i+1) z - alignAt d e i z - noiseAt d e i z| ≤ b*d.r^2 := by
  obtain ⟨hs,he,_⟩ := hr i hi (active_live h ha)
  have hh := (ha i le_rfl).1.le
  have hw := d.rpos
  have hb := h.pos
  have hσ : |d.σ - 1| ≤ 3*d.r/5 := abs_le.mpr (by constructor <;> linarith [hn.1,hn.2])
  rw [hs,show d.σ*alignAt d e i z + noiseAt d e i z + errorAt d e i z -
      alignAt d e i z - noiseAt d e i z =
    (d.σ-1)*alignAt d e i z + errorAt d e i z by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h₁ := mul_le_mul hσ hh (abs_nonneg _) (by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (add_le_add hh
    (mul_le_mul_of_nonneg_right h.offset hw.le)) (show 0 ≤ 1/100*d.r by positivity)
  linarith only [h₁,h₂,he,mul_pos hb (sq_pos_of_pos hw)]

theorem close_before (h : Calibrated d b) (hn : near d.r d.σ)
    (hr : Recursion d e (1/100) z) (hy : Mild d e z b) (hi : i ≤ d.m)
    (ha : ∀ k < i, Interior d e z b k) (hj : j ≤ i) (hji : i ≤ j + 2*width d.r) :
    |alignAt d e i z - alignAt d e j z| < b*d.r/2 := by
  let f := fun k => alignAt d e (k+1) z - alignAt d e k z - noiseAt d e k z
  have hb := h.pos
  have hw := d.rpos
  have hs : |∑ k ∈ Ico j i, f k| ≤ b*d.r/5 := by
    refine (abs_sum_le_sum_abs _ _).trans
      ((sum_le_sum (g := fun _ => b*d.r^2) ?_).trans ?_)
    · intro k hk
      have hk' := (mem_Ico.mp hk).2
      exact one_drift h hn hr (hk'.trans_le hi) (fun l hl => ha l (hl.trans_lt hk'))
    · rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
      have hz : ((i-j:ℕ):ℝ) ≤ 2*(width d.r:ℝ) :=
        by exact_mod_cast (show i-j ≤ 2*width d.r by omega)
      linarith only [mul_le_mul_of_nonneg_right hz (show 0 ≤ b*d.r^2 by positivity),
        mul_le_mul_of_nonneg_left h.widthCap (show 0 ≤ b*d.r by positivity)]
  unfold f at hs
  rw [sum_sub_distrib,sum_Ico_sub (fun k => alignAt d e k z) hj] at hs
  have htri := abs_sub_le (alignAt d e i z - alignAt d e j z) (∑ k ∈ Ico j i, noiseAt d e k z) 0
  rw [sub_zero,sub_zero] at htri
  linarith only [htri,hs,hy j i hj hi hji,mul_pos hb hw]

theorem large_block (h : Calibrated d b) (hn : near d.r d.σ)
    (hr : Recursion d e (1/100) z) (ht : Tight d e z true b)
    (hs : |alignAt d e 0 z| < b/20*d.r) (hy : Mild d e z b) :
    ∃ j ∈ range (d.m / width d.r), ∀ k ∈ block d.r j,
      live d e z k ∧ b*d.r/2 ≤ |alignAt d e k z| := by
  obtain ⟨i,hi,hcross,ha⟩ := grow h hr ht
  have hh (k : ℕ) (hk : k ≤ i) (hk' : i ≤ k + 2*width d.r) :
      b*d.r/2 ≤ |alignAt d e k z| := by
    have h₁ := close_before h hn hr hy hi ha hk hk'
    have h₂ := abs_abs_sub_abs_le (alignAt d e i z) (alignAt d e k z)
    linarith only [hcross,h₁,h₂,le_abs_self (|alignAt d e i z| - |alignAt d e k z|)]
  have hc : 2*width d.r < i := by
    by_contra! hc
    linarith only [hs,hh 0 (Nat.zero_le _) (by omega),mul_pos h.pos d.rpos]
  obtain ⟨j,hj,hb⟩ := preceding h.widthPos hi hc
  refine ⟨j,hj,fun k hk => ?_⟩
  obtain ⟨hk₁,hk₂⟩ := hb k hk
  exact ⟨active_live h (fun l hl => ha l (hl.trans_lt hk₁)),hh k hk₁.le hk₂⟩

theorem far_reject (h : Calibrated d b) (hf : far d.r d.σ)
    (hr : Recursion d e (1/100) z) (ht : Tight d e z false b)
    (hs : |alignAt d e 0 z| < b/20*d.r) (hy : Accurate d e z b) : ¬ Success d z b := by
  rintro ⟨j,hj,hj'⟩
  have hl (k : ℕ) (hk : k ∈ block d.r j) : live d e z k :=
    active_live h (fun l hl => (contract h hr ht hs
      (hl.trans (mem_range.mp (block_valid hj hk)).le)).1)
  have hu : (∑ k ∈ block d.r j, alignAt d e k z ^ 2 * gainAt d e k z) ≤
      width d.r * (2 * (b/10*d.r)^2) := by
    refine (sum_le_sum (g := fun _ => 2 * (b/10*d.r)^2) ?_).trans_eq
      (by rw [sum_const,block_card,nsmul_eq_mul])
    intro k hk
    have hk' := mem_range.mp (block_valid hj hk)
    have ha := (contract h hr ht hs hk'.le).2.le
    have hg : gainAt d e k z ≤ 2 := by
      unfold far at hf
      linarith only [(abs_le.mp (hr k hk' (hl k hk)).2.2).2,hf,d.rpos]
    rw [mul_comm,← sq_abs]
    exact mul_le_mul hg (pow_le_pow_left₀ (abs_nonneg _) ha _) (sq_nonneg _) (by norm_num)
  have hm := (abs_le.mp (le_of_not_gt fun h' => hy j hj ⟨hl,h'⟩)).2
  rw [block_card] at hm
  have hw : (0:ℝ) < width d.r := by exact_mod_cast h.widthPos
  linarith only [hm,hu,hj',mul_pos (mul_pos hw (pow_pos h.pos 2)) (pow_pos d.rpos 2)]

theorem near_accept (h : Calibrated d b) (hn : near d.r d.σ)
    (hr : Recursion d e (1/100) z) (ht : Tight d e z true b)
    (hs : |alignAt d e 0 z| < b/20*d.r) (hy : Mild d e z b)
    (he : Accurate d e z b) : Success d z b := by
  obtain ⟨j,hj,hb⟩ := large_block h hn hr ht hs hy
  refine ⟨j,hj,?_⟩
  have hu : width d.r * ((b*d.r/2)^2 * (1/2)) ≤
      ∑ k ∈ block d.r j, alignAt d e k z ^ 2 * gainAt d e k z := by
    refine le_trans (le_of_eq ?_) (sum_le_sum (f := fun _ => (b*d.r/2)^2 * (1/2)) ?_)
    · rw [sum_const,block_card,nsmul_eq_mul]
    intro k hk
    have hk' := mem_range.mp (block_valid hj hk)
    obtain ⟨hl,ha⟩ := hb k hk
    have hg : 1/2 ≤ gainAt d e k z := by
      linarith only [(abs_le.mp (hr k hk' hl).2.2).1, hn.1, d.rpos]
    have h0 := mul_pos h.pos d.rpos
    rw [← sq_abs (alignAt d e k z)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) ha _) hg (by norm_num) (sq_nonneg _)
  have hm := (abs_le.mp (le_of_not_gt fun h' =>
    he j hj ⟨fun k hk => (hb k hk).1,h'⟩)).1
  rw [block_card] at hm
  have hw : (0:ℝ) < width d.r := by exact_mod_cast h.widthPos
  linarith only [hm,hu,mul_pos (mul_pos hw (pow_pos h.pos 2)) (pow_pos d.rpos 2)]

end GraphClustering.TrialSearch
end
