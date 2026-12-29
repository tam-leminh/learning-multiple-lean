module

public import TrialIncrement

/-! Prefix bounds for the contracting and growing trials. Simultaneous control of all intervals avoids optional stopping. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.TrialSearch
open GraphClustering.Probe

variable {n p i : ℕ}

variable {d : Regime n p} {e : Start p} {z : Sample n p} {b : ℝ} {q : Bool}

theorem excursion (x f : ℕ → ℝ) {r a : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (ha : 0 ≤ a)
    (hh : ∀ j < i, x (j+1)^2 ≤ (1-r/2)*x j^2 + a*r/2 + f j) :
    ∃ j ≤ i, x i^2 ≤ x 0^2 + a + ∑ k ∈ Ico j i, f k := by
  induction i with
  | zero => exact ⟨0,le_rfl,by simpa using ha⟩
  | succ i ih =>
    obtain ⟨j,hj,hhj⟩ := ih (fun k hk => hh k (by omega))
    by_cases hu : x i^2 ≤ a
    · refine ⟨i,by omega,?_⟩
      rw [sum_Ico_succ_top (by omega),Ico_self,sum_empty]
      linarith only [hh i (by omega),sq_nonneg (x 0),
        mul_le_mul_of_nonneg_left hu (show 0 ≤ 1-r/2 by linarith)]
    · refine ⟨j,by omega,?_⟩
      rw [sum_Ico_succ_top hj]
      linarith only [hh i (by omega),hhj,mul_le_mul_of_nonneg_left (le_of_not_ge hu) hr.le]

structure Calibrated (d : Regime n p) (b : ℝ) : Prop where
  pos : 0 < b
  small : b ≤ 1/4
  budget : b^2 ≤ d.κ/16
  initial : 6*varCap d.L ≤ b^2*mass d/1000
  loss : 3*varCap d.L*d.r*d.m ≤ d.κ*mass d/16
  growth : 2*b^2*mass d ≤ floorVar d/2*d.r*d.m
  offset : d.ξ ≤ b
  widthPos : 0 < width d.r
  widthCap : (width d.r : ℝ)*d.r ≤ 1/10

def elapsed (d : Regime n p) (e : Start p) (z : Sample n p) (i : ℕ) :=
  d.r * ∑ k ∈ range i, X d e z k ^ 2

def Interior (d : Regime n p) (e : Start p) (z : Sample n p) (b : ℝ) (i : ℕ) : Prop :=
  |alignAt d e i z| < b*d.r ∧ elapsed d e z i < d.κ*mass d/2

def Tight (d : Regime n p) (e : Start p) (z : Sample n p) (q : Bool) (b : ℝ) : Prop :=
   ∀ j i, j ≤ i → i ≤ d.m → ∑ k ∈ Ico j i, Δ d e q z k < b^2*mass d/1000

theorem X_sq (d : Regime n p) (e : Start p) (z : Sample n p) (i : ℕ) :
    X d e z i ^ 2 = n*d.r*alignAt d e i z ^ 2 := by
  rw [X,mul_pow,factor_sq]

theorem scaled_iff (d : Regime n p) (e : Start p) (z : Sample n p) (i : ℕ) {a : ℝ}
    (ha : 0 < a) : |alignAt d e i z| < a*d.r ↔ X d e z i^2 < a^2*mass d := by
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hr := d.rpos
  rw [← sq_lt_sq₀ (abs_nonneg _) (by positivity : 0 ≤ a*d.r),sq_abs,X_sq,
    show a^2*mass d = (n:ℝ)*d.r*(a*d.r)^2 by unfold mass; ring,
    mul_lt_mul_iff_right₀ (by positivity : (0:ℝ) < n*d.r)]

theorem active_live (h : Calibrated d b) (hh : ∀ j ≤ i, Interior d e z b j) :
    live d e z i := by
  rw [live_iff]
  intro k hk
  obtain ⟨ha,hs⟩ := hh k hk
  refine ⟨ha.le.trans (mul_le_mul_of_nonneg_right (by linarith [h.small]) d.rpos.le),?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast d.npos
  have hr := d.rpos
  simp only [elapsed,X_sq,← mul_sum,mass] at hs
  have hs' : (∑ j ∈ range k, alignAt d e j z ^ 2) < d.κ*d.r/2 := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ n*d.r^2 by positivity)
    linarith only [hs]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha.le 2
  rw [sq_abs,mul_pow] at h₁
  have h₂ : d.r^2 ≤ d.r := by nlinarith [d.rsmall]
  rw [sum_range_succ]
  linarith only [hs',h₁,mul_le_mul h.budget h₂ (sq_nonneg _) (by linarith [d.kpos]),
    mul_pos d.kpos hr]

theorem delta_controls (q : Bool) (hr : Recursion d e (1/100) z)
    (hi : i < d.m) (hl : live d e z i) :
    χ q * X d e z (i+1)^2 ≤ (χ q - d.r/2)*X d e z i^2 + drift d q * d.r + Δ d e q z i := by
  obtain ⟨ha,he,_⟩ := hr i hi hl
  have hf := factor_pos d
  have he' : |factor d * errorAt d e i z| ≤ d.r/100*(|X d e z i| + offset d) := by
    rw [X,abs_mul,abs_mul,abs_of_pos hf,offset]
    exact (mul_le_mul_of_nonneg_left he hf.le).trans_eq (by ring)
  have hx : X d e z (i+1) = d.σ * X d e z i + factor d * noiseAt d e i z +
      factor d * errorAt d e i z := by
    rw [X,X,ha]
    ring
  have hΔ : Δ d e q z i = envelope q d.r d.σ (offset d) (X d e z i) (factor d * noiseAt d e i z)
      - ((χ q - d.r/2)*X d e z i^2 + drift d q * d.r) := rfl
  rw [hx,hΔ,add_sub_cancel]
  exact signed_error q d.rpos d.rsmall he'

theorem aggregate (h : Calibrated d b) (hr : Recursion d e (1/100) z)
    (ht : Tight d e z q b) (hi : i ≤ d.m) (hh : ∀ j < i, Interior d e z b j) :
    χ q * (X d e z i^2 - X d e z 0^2) + elapsed d e z i/2 <
      drift d q*d.r*i + b^2*mass d/1000 := by
  have hn : ∑ k ∈ range i, Δ d e q z k < b^2*mass d/1000 := by
    simpa using ht 0 i (Nat.zero_le i) hi
  have hs : (∑ k ∈ range i, (χ q * (X d e z (k+1)^2-X d e z k^2) +
        d.r/2*X d e z k^2)) ≤ ∑ k ∈ range i, (drift d q*d.r + Δ d e q z k) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    have hl := active_live (e := e) (z := z) (i := k) h
      (fun j hj => hh j (hj.trans_lt hk'))
    linarith only [delta_controls q hr (hk'.trans_le hi) hl]
  rw [sum_add_distrib,← mul_sum,← mul_sum,
    sum_range_sub (fun j => X d e z j^2),sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  unfold elapsed
  linarith only [hs,hn]

theorem contract (h : Calibrated d b) (hr : Recursion d e (1/100) z)
    (ht : Tight d e z false b) (hs : |alignAt d e 0 z| < b/20*d.r) (hi : i ≤ d.m) :
    Interior d e z b i ∧ |alignAt d e i z| < b/10*d.r := by
  have hb := h.pos
  have hv := cap_pos d
  have h0 := (scaled_iff d e z 0 (by positivity : 0 < b/20)).mp hs
  have hw := d.rpos
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have hh (j : ℕ) (hj : j < i) := (ih j hj (hj.le.trans hi)).1
    have hs' := aggregate h hr ht hi hh
    change 1 * _ + _ < 3*varCap d.L*d.r*(i:ℝ) + _ at hs'
    have htime := mul_le_mul_of_nonneg_left (show (i:ℝ) ≤ d.m by exact_mod_cast hi)
      (show 0 ≤ 3*varCap d.L*d.r by positivity)
    have hel : elapsed d e z i < d.κ*mass d/2 := by
      linarith only [htime,h.loss,h0,hs',sq_nonneg (X d e z i),
        mul_le_mul_of_nonneg_right h.budget (mass_pos d).le,mul_pos d.kpos (mass_pos d)]
    have hc (j : ℕ) (hj : j < i) :
        X d e z (j+1)^2 ≤ (1-d.r/2)*X d e z j^2 + (6*varCap d.L)*d.r/2 + Δ d e false z j := by
      have hl := active_live (e := e) (z := z) (i := j) h
        (fun k hk => hh k (hk.trans_lt hj))
      have hu := delta_controls false hr (hj.trans_le hi) hl
      change 1*_ ≤ (1-d.r/2)*_ + 3*varCap d.L*d.r + _ at hu
      linarith only [hu]
    obtain ⟨j,hj,hj'⟩ := excursion _ _ d.rpos d.rsmall (by positivity) hc
    have hh' : |alignAt d e i z| < b/10*d.r := by
      apply (scaled_iff d e z i (by positivity : 0 < b/10)).mpr
      linarith only [hj',ht j i hj hi,h.initial,h0,mul_pos (pow_pos hb 2) (mass_pos d)]
    exact ⟨⟨hh'.trans_le (mul_le_mul_of_nonneg_right (by linarith) hw.le),hel⟩,hh'⟩

theorem grow (h : Calibrated d b) (hr : Recursion d e (1/100) z)
    (ht : Tight d e z true b) :
    ∃ i ≤ d.m, b*d.r ≤ |alignAt d e i z| ∧ ∀ j < i, Interior d e z b j := by
  have hv := floorVar_pos d
  have hw := d.rpos
  have hh (i : ℕ) (hi : i ≤ d.m) (hprev : ∀ j < i, Interior d e z b j)
      (hs : |alignAt d e i z| < b*d.r) : Interior d e z b i ∧ i < d.m := by
    have hu := aggregate h hr ht hi hprev
    change -1 * _ + _ < -floorVar d/2*d.r*(i:ℝ) + _ at hu
    have hx := (scaled_iff d e z i h.pos).mp hs
    have ht' : 0 ≤ floorVar d/2*d.r*i := by positivity
    refine ⟨⟨hs,?_⟩,lt_of_le_of_ne hi ?_⟩
    · linarith only [hu,hx,ht',sq_nonneg (X d e z 0),
        mul_le_mul_of_nonneg_right h.budget (mass_pos d).le,mul_pos d.kpos (mass_pos d)]
    · intro hi'
      subst i
      have he : 0 ≤ elapsed d e z d.m :=
        mul_nonneg hw.le (sum_nonneg fun _ _ => sq_nonneg _)
      linarith only [hu,hx,sq_nonneg (X d e z 0),he,h.growth,mul_pos (pow_pos h.pos 2) (mass_pos d)]
  by_contra hno
  have hstay (i : ℕ) (hi : i ≤ d.m) : Interior d e z b i ∧ i < d.m := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have hprev (j : ℕ) (hj : j < i) := (ih j hj (hj.le.trans hi)).1
      exact hh i hi hprev (lt_of_not_ge fun hlu => hno ⟨i,hi,hlu,hprev⟩)
  exact lt_irrefl _ (hstay d.m le_rfl).2

end GraphClustering.TrialSearch
end
