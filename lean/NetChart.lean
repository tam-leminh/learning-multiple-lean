module

public import NetInteraction

/-! All eight information patterns use the required number of coordinates. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


abbrev Key (ℓ : ℕ) := Axis ℓ × Bool × Bool

def HasKey (η : Param ℓ) (g : Given) (e : Triple ℓ) (w : Key ℓ) :=
  Dominates η g e w.1 w.2.1 ∧ (w.2.2 = true ↔ 0 ≤ e.2.2)

theorem key_exists (hℓ : 2 ≤ ℓ) (η : Param ℓ) (g : Given) (e : Triple ℓ) :
    ∃ w, HasKey η g e w := by
  obtain ⟨p,b,h⟩ := dominant hℓ η g e
  exact ⟨(p,b,decide (0 ≤ e.2.2)),h,decide_eq_true_iff⟩

def key (η : Param ℓ) (g : Given) (e : Triple ℓ) : Key ℓ :=
  if h : 2 ≤ ℓ then (key_exists h η g e).choose else ((false,0),false,false)

theorem key_spec (hℓ : 2 ≤ ℓ) (η : Param ℓ) (g : Given) (e : Triple ℓ) :
    HasKey η g e (key η g e) := by
  rw [key,dite_eq_left hℓ]
  exact (key_exists hℓ η g e).choose_spec

def kept (g : Given) (w : Key ℓ) : Finset (Axis ℓ) :=
  if g 0 = true ∧ g 1 = true then (axes ℓ g).erase w.1 else axes ℓ g

abbrev Field (ℓ : ℕ) := Option (Axis ℓ)

def fields (g : Given) (w : Key ℓ) : Finset (Field ℓ) :=
  let S := (kept g w).image some
  if g 0 = false ∧ g 1 = false then insert none S else S

def read (e : Triple ℓ) : Field ℓ → ℝ
  | none => e.2.2
  | some i => val e i

theorem unknown_eq (g : Given) :
    unknown g = (if g 0 then 0 else 1) + (if g 1 then 0 else 1) +
      (if g 2 then 0 else 1) := by
  rw [unknown,card_filter]
  simp only [Fin.sum_univ_succ]
  cases h : g 0 <;> cases h' : g 1 <;> cases h'' : g 2 <;> simp [h',h'']

theorem fields_card {w : Key ℓ} (hℓ : 2 ≤ ℓ) (hw : HasKey η g e w) :
    (fields g w).card = dimension ℓ g := by
  have hp := hw.1.1
  have hn : none ∉ (kept g w).image some := by simp
  have he : ((kept g w).image some).card = (kept g w).card :=
    card_image_of_injective _ (Option.some_injective _)
  rw [dimension,unknown_eq]
  have eh := card_erase_of_mem hp
  have hx : (fields g w).card =
      (kept g w).card + if g 0 = false ∧ g 1 = false then 1 else 0 := by
    unfold fields
    dsimp only
    split
    · rw [card_insert_of_notMem hn,he]
    · rw [he,add_zero]
  rw [hx]
  cases h : g 0 <;> cases h' : g 1 <;> cases h'' : g 2 <;>
    simp [kept,h,h',h'',eh,axes_card] <;> omega

omit [NeZero ℓ] in
theorem read_le (e f : Triple ℓ) (i : Field ℓ) : |read e i - read f i| ≤ dist e f := by
  rw [triple_dist]
  cases i with
  | none => exact le_max_right _ _
  | some p =>
    refine le_trans ?_ (le_max_left _ _)
    rw [blockDist,Prod.dist_eq]
    obtain ⟨b,i⟩ := p
    cases b
    · exact ((dist_pi_le_iff dist_nonneg).mp (le_rfl : dist e.1 f.1 ≤ dist e.1 f.1) i
        |>.trans (le_max_left _ _))
    exact ((dist_pi_le_iff dist_nonneg).mp (le_rfl : dist e.2.1 f.2.1 ≤ dist e.2.1 f.2.1) i
      |>.trans (le_max_right _ _))

def fieldWidth (ℓ : ℕ) (δ R τ₀ B c K : ℝ) :=
  max (thick δ R τ₀ B c K) (spread δ K (2*ℓ+1))

def diameter (ℓ : ℕ) (δ R τ₀ B c K L : ℝ) :=
  let W := fieldWidth ℓ δ R τ₀ B c K
  max W (max 1 ((L*W + K) / sensitivity δ τ₀ c))

omit [NeZero ℓ] in
theorem diameter_one : 1 ≤ diameter ℓ δ R τ₀ B c K L :=
  le_trans (le_max_left _ _) (le_max_right _ _)

theorem keep {w : Key ℓ} {i : Axis ℓ} (hi : i ∈ kept g w) :
    some i ∈ fields g w := by
  unfold fields
  dsimp only
  split <;> simp [hi]

theorem Range.field_control (h : Range η δ R τ₀ τ B c)
    (he : Valid η τ₀ τ B e) (hf : Valid η τ₀ τ B f) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hK : 0 ≤ K) (hl : Layer η g e f (K*s^2)) {w : Key ℓ}
    (he' : HasKey η g e w) (hf' : HasKey η g f w)
    (hh : ∀ i ∈ fields g w, |read f i - read e i| ≤ s) :
    blockDist e f ≤ fieldWidth ℓ δ R τ₀ B c K * s := by
  have hu (i) (hi : i ∈ kept g w) : |val f i-val e i| ≤ s := hh _ (keep hi)
  by_cases hx : g 0 = true ∧ g 1 = true ∧
      (axes ℓ g).card*s ≤ |val f w.1-val e w.1|
  · refine (h.cone he hf hs hK hx.1 hx.2.1 hl he'.1 hf'.1 ?_ hx.2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)
    simpa only [kept,hx.1,hx.2.1,and_self,ite_true] using hu
  refine le_trans (h.block_near he hf hs hs' hK (L := 2*ℓ+1) (by positivity) hl ?_)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hs)
  intro i hi
  by_cases hk : i ∈ kept g w
  · exact (hu i hk).trans (le_mul_of_one_le_left hs (by simp))
  unfold kept at hk
  split at hk
  · rename_i hg
    have heq : i = w.1 := by by_contra hn; exact hk (mem_erase.mpr ⟨hn,hi⟩)
    have hc : (axes ℓ g).card ≤ 2*ℓ+1 := by rw [axes_card]; omega
    rw [heq]
    exact (le_of_not_ge (fun hab => hx ⟨hg.1,hg.2,hab⟩)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hs)
  exact (hk hi).elim

theorem Range.cell_diameter (h : Range η δ R τ₀ τ B c)
    (hL : 0 ≤ L) (hcost : LipschitzCost ℓ δ R τ B L)
    (he : Valid η τ₀ τ B e) (hf : Valid η τ₀ τ B f) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hK : 0 ≤ K) (hl : Layer η g e f (K*s^2)) {w : Key ℓ}
    (he' : HasKey η g e w) (hf' : HasKey η g f w)
    (hh : ∀ i ∈ fields g w, |read f i - read e i| ≤ s) :
    dist e f ≤ diameter ℓ δ R τ₀ B c K L * s := by
  have hw := h.field_control he hf hs hs' hK hl he' hf' hh
  have hd : s ≤ diameter ℓ δ R τ₀ B c K L * s :=
    le_mul_of_one_le_left hs diameter_one
  rw [triple_dist]
  refine max_le (hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hs)) ?_
  cases ht : g 0
  · cases hv : g 1
    · rw [abs_sub_comm]
      exact (show |f.2.2-e.2.2| ≤ s from hh none (by simp [fields,ht,hv])).trans hd
    have ht' := sensitivity_pos h.pos h.weak h.coercive.positive
    have ha : SameSign e.2.2 f.2.2 := he'.2.symm.trans hf'.2
    have hb := h.interaction_gap hcost he hf ha
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans
      (le_max_right _ _)) hs)
    rw [div_mul_eq_mul_div,le_div_iff₀ ht',mul_comm]
    exact hb.trans ((add_le_add (mul_le_mul_of_nonneg_left hw hL)
      ((hl.strength hv).trans (mul_le_mul_of_nonneg_left (show s^2 ≤ s by nlinarith) hK))).trans_eq
      (by ring))
  rw [hl.interaction ht,sub_self,abs_zero]
  exact hs.trans hd

end GraphClustering.CandidateNet
end
