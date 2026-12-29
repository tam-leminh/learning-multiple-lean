module

public import NetChart

/-! Local counts via an injection into coordinate cells. The coordinate choice is only used in the proof. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.Cube
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.CandidateNet


variable {ℓ : ℕ} [NeZero ℓ] {δ R τ₀ τ B c C K L U V a b r s t : ℝ}
variable {η ξ : Param ℓ} {e f : Triple ℓ} {u v : Vec ℓ} {g : Given}


def bucket (z r s x : ℝ) := ⌊(x-z+r)/s⌋₊

def bins (r s : ℝ) := ⌊2*r/s⌋₊ + 1

theorem bucket_lt {x z : ℝ} (hs : 0 < s) (hx : |x-z| ≤ r) :
    bucket z r s x < bins r s := by
  apply Nat.lt_succ_of_le
  exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hs.le)

theorem same_bucket {x y z : ℝ} (hs : 0 < s) (hx : |x-z| ≤ r) (hy : |y-z| ≤ r)
    (hh : bucket z r s x = bucket z r s y) : |x-y| ≤ s := by
  have ha : 0 ≤ (x-z+r)/s := div_nonneg (by linarith [(abs_le.mp hx).1]) hs.le
  have hb : 0 ≤ (y-z+r)/s := div_nonneg (by linarith [(abs_le.mp hy).1]) hs.le
  have h₁ := (le_div_iff₀ hs).mp (Nat.floor_le ha)
  have h₂ := (le_div_iff₀ hs).mp (Nat.floor_le hb)
  have h₃ := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((x-z+r)/s))
  have h₄ := (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one ((y-z+r)/s))
  unfold bucket at hh
  rw [hh] at h₁ h₃
  rw [abs_le]
  constructor <;> linarith

theorem bins_le (hs : 0 < s) (hr : s ≤ r) :
    (bins r s : ℝ) ≤ 3 * (r/s) := by
  have hr' := hs.trans_le hr
  unfold bins
  rw [Nat.cast_add,Nat.cast_one]
  have hl := (one_le_div hs).mpr hr
  have hh := Nat.floor_le (show 0 ≤ 2*r/s by positivity)
  rw [mul_div_assoc] at hh ⊢
  linarith

def enumerate (g : Given) (w : Key ℓ) (h : (fields g w).card = dimension ℓ g) :
    Fin (dimension ℓ g) ≃ ↥(fields g w) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,h])

theorem bucket_code (hs : 0 < s) (z : Triple ℓ) {S : Finset (Triple ℓ)}
    (hr : ∀ e ∈ S, dist e z ≤ r) (hℓ : 2 ≤ ℓ) (η : Param ℓ) (g : Given) :
    ∃ code : ↥S → Key ℓ × (Fin (dimension ℓ g) → Fin (bins r s)),
      ∀ e f, code e = code f → ∃ w, HasKey η g e.1 w ∧ HasKey η g f.1 w ∧
        ∀ i ∈ fields g w, |read f.1 i - read e.1 i| ≤ s := by
  have hb (e : ↥S) (i : Field ℓ) : |read e.1 i - read z i| ≤ r :=
    (read_le _ _ _).trans (hr _ e.2)
  let data := fun (e : ↥S) (i : Field ℓ) =>
    (⟨bucket (read z i) r s (read e.1 i),bucket_lt hs (hb e i)⟩ : Fin (bins r s))
  let enc := fun (e : ↥S) w (hw : (fields g w).card = dimension ℓ g)
    (i : Fin (dimension ℓ g)) => data e (enumerate g w hw i)
  refine ⟨fun e => (key η g e.1,enc e _ (fields_card hℓ (key_spec hℓ η g e.1))),?_⟩
  intro e f he
  have hk : key η g e.1 = key η g f.1 := congrArg Prod.fst he
  have hh := congrArg Prod.snd he
  dsimp only at hh
  have heq (w w' : Key ℓ) (h : (fields g w).card = dimension ℓ g)
      (h' : (fields g w').card = dimension ℓ g) (hw : w = w') : enc f w h = enc f w' h' := by
    subst w'
    rfl
  have hp := fields_card hℓ (key_spec hℓ η g e.1)
  have hc := (heq _ _ hp (fields_card hℓ (key_spec hℓ η g f.1)) hk).trans hh.symm
  refine ⟨_,key_spec hℓ η g e.1,hk.symm ▸ key_spec hℓ η g f.1,?_⟩
  intro i hi
  obtain ⟨a,ha⟩ := (enumerate g _ hp).surjective ⟨i,hi⟩
  apply same_bucket hs (hb f i) (hb e i)
  have H := congrFun hc a
  unfold enc at H
  rw [ha] at H
  exact congrArg Fin.val H

def Separated (S : Finset (Triple ℓ)) (r : ℝ) : Prop :=
  ∀ e ∈ S, ∀ f ∈ S, dist e f ≤ r → e = f

structure Selected (η : Param ℓ) (τ₀ τ B : ℝ) (g : Given)
    (s K D : ℝ) (S : Finset (Triple ℓ)) : Prop where
  valid : ∀ e ∈ S, Valid η τ₀ τ B e
  layer : ∀ e ∈ S, ∀ f ∈ S, Layer η g e f (K*s^2)
  separated : Separated S (D*s)

omit [NeZero ℓ] in
theorem Selected.subset {S U : Finset (Triple ℓ)} (hs : Selected η τ₀ τ B g s K L S)
    (hu : U ⊆ S) : Selected η τ₀ τ B g s K L U :=
  ⟨fun _ he => hs.valid _ (hu he),fun _ he _ hf => hs.layer _ (hu he) _ (hu hf),
    fun _ he _ hf => hs.separated _ (hu he) _ (hu hf)⟩

theorem Range.count_bins (h : Range η δ R τ₀ τ B c)
    (hℓ : 2 ≤ ℓ) (hL : 0 ≤ L) (hcost : LipschitzCost ℓ δ R τ B L)
    (hs : 0 < s) (hs' : s ≤ 1) (hK : 0 ≤ K) {S : Finset (Triple ℓ)}
    (hS : Selected η τ₀ τ B g s K (diameter ℓ δ R τ₀ B c K L) S)
    (z : Triple ℓ) (hz : ∀ e ∈ S, dist e z ≤ r) :
    S.card ≤ Fintype.card (Key ℓ) * (bins r s)^(dimension ℓ g) := by
  obtain ⟨code,hcode⟩ := bucket_code hs z hz hℓ η g
  have hinj : Function.Injective code := by
    intro e f hef
    obtain ⟨w,he,hf,hh⟩ := hcode e f hef
    exact Subtype.ext (hS.separated _ e.2 _ f.2
      (h.cell_diameter hL hcost (hS.valid _ e.2) (hS.valid _ f.2) hs.le hs' hK
        (hS.layer _ e.2 _ f.2) he hf hh))
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
    using Fintype.card_le_of_injective code hinj

def countFactor (ℓ : ℕ) (g : Given) (M : ℝ) :=
  (Fintype.card (Key ℓ):ℝ) * (3 * M) ^ dimension ℓ g

theorem Range.count_near (h : Range η δ R τ₀ τ B c)
    (hℓ : 2 ≤ ℓ) (hL : 0 ≤ L) (hcost : LipschitzCost ℓ δ R τ B L)
    (hs : 0 < s) (hs' : s ≤ 1) (hK : 0 ≤ K) {S : Finset (Triple ℓ)}
    (hS : Selected η τ₀ τ B g s K (diameter ℓ δ R τ₀ B c K L) S)
    {M : ℝ} (hM : 1 ≤ M) (hr : s ≤ r)
    (z : Triple ℓ) (hz : ∀ e ∈ S, dist e z ≤ M*r) :
    (S.card:ℝ) ≤ countFactor ℓ g M * (r/s)^(dimension ℓ g) := by
  have hr' := hs.trans_le hr
  have hm := zero_lt_one.trans_le hM
  have hn := h.count_bins hℓ hL hcost hs hs' hK hS z hz
  have hb := bins_le hs (hr.trans (le_mul_of_one_le_left hr'.le hM))
  have he : (S.card:ℝ) ≤ (Fintype.card (Key ℓ):ℝ) * (bins (M*r) s:ℝ)^dimension ℓ g :=
    by exact_mod_cast hn
  refine he.trans (le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hb _) (by positivity)) (le_of_eq ?_))
  rw [countFactor,mul_assoc,← mul_pow,mul_div_assoc,mul_assoc]

omit [NeZero ℓ] in
theorem Valid.dist_zero (h : Valid η τ₀ τ B e) (ht : τ < 1) :
    dist e 0 ≤ 4 := by
  rw [dist_zero_right,Prod.norm_def,Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_)
    (max_le ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i => ?_) ?_)
  · rw [Real.norm_eq_abs,abs_of_nonneg (h.q_nonneg i)]
    exact h.q_le i
  · rw [Real.norm_eq_abs,abs_of_nonneg (h.r_nonneg i)]
    exact (h.r_le i).trans (by norm_num)
  rw [Real.norm_eq_abs]
  linarith only [h.abs_le,ht]

theorem Range.total (h : Range η δ R τ₀ τ B c)
    (hℓ : 2 ≤ ℓ) (hL : 0 ≤ L) (hcost : LipschitzCost ℓ δ R τ B L)
    (hs : 0 < s) (hs' : s ≤ 1) (hK : 0 ≤ K) {S : Finset (Triple ℓ)}
    (hS : Selected η τ₀ τ B g s K (diameter ℓ δ R τ₀ B c K L) S) :
    (S.card:ℝ) ≤ countFactor ℓ g 4 * (1/s)^(dimension ℓ g) :=
  h.count_near hℓ hL hcost hs hs' hK hS (by norm_num) hs' 0 fun _ he =>
    ((hS.valid _ he).dist_zero h.strong).trans_eq (by ring)

end GraphClustering.CandidateNet
end
