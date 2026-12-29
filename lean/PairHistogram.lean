module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! Exact histogram multiplicities for labelled slots and arbitrary finite alphabets. -/

@[expose] public section
noncomputable section
open Finset Fintype Filter Real
open scoped Topology Classical
namespace GraphClustering.PairCount

variable {C I J : Type} [Fintype C] [Fintype I] [Fintype J]


abbrev Bin (f : I → C) (c : C) := {i // f i = c}

def hist (f : I → C) (c : C) := Fintype.card (Bin f c)

theorem hist_sum (f : I → C) : ∑ c, hist f c = Fintype.card I := by
  simpa only [hist,Bin,Fintype.card_sigma] using Fintype.card_congr (Equiv.sigmaFiberEquiv f)

omit [Fintype C] in
theorem hist_eq (f : I → C) (c : C) :
    hist f c = ∑ i, if f i = c then 1 else 0 := by
  unfold hist Bin
  rw [Fintype.card_subtype]
  simp

theorem hist_prod (f : I → C) {M : Type} [CommMonoid M] (a : C → M) :
    ∏ i, a (f i) = ∏ c, a c ^ hist f c := by
  rw [← Equiv.prod_comp (Equiv.sigmaFiberEquiv f) (fun i => a (f i)),Fintype.prod_sigma]
  exact prod_congr rfl fun c _ => by
    have h (y : Bin f c) : f y.val = c := y.2
    simp [Equiv.sigmaFiberEquiv,h,hist]

theorem hist_add (f : I → C) {M : Type} [AddCommMonoid M] (a : C → M) :
    ∑ i, a (f i) = ∑ c, hist f c • a c := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv f) (fun i => a (f i)),Fintype.sum_sigma]
  exact sum_congr rfl fun c _ => by
    have h (y : Bin f c) : f y.val = c := y.2
    simp [Equiv.sigmaFiberEquiv,h,hist]

omit [Fintype C] in
theorem hist_comp (f : I → C) (e : J ≃ I) : hist (f ∘ e) = hist f := by
  ext c
  rw [hist_eq,hist_eq]
  exact Equiv.sum_comp e (fun i => if f i = c then (1:ℕ) else 0)

omit [Fintype C] [Fintype I] [Fintype J] in
def fromBins {f : I → C} {g : J → C} (e : ∀ c, Bin f c ≃ Bin g c) : I ≃ J :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g))

omit [Fintype C] [Fintype I] [Fintype J] in
theorem fromBins_val {f : I → C} {g : J → C} (e : ∀ c, Bin f c ≃ Bin g c) (i : I) :
    fromBins e i = (e (f i) ⟨i,rfl⟩).1 := rfl

omit [Fintype C] [Fintype I] [Fintype J] in
theorem fromBins_comp {f : I → C} {g : J → C} (e : ∀ c, Bin f c ≃ Bin g c) :
    g ∘ fromBins e = f := funext fun i => (e (f i) ⟨i,rfl⟩).2

section
omit [Fintype C] [Fintype I] [Fintype J]
variable {f : I → C} {g : J → C}

def toBins (e : I ≃ J) (he : g ∘ e = f) (c : C) : Bin f c ≃ Bin g c where
  toFun i := ⟨e i.1,(congrFun he i.1).trans i.2⟩
  invFun j := ⟨e.symm j.1,by rw [← he,Function.comp_apply,e.apply_symm_apply]; exact j.2⟩
  left_inv i := Subtype.ext (e.symm_apply_apply _)
  right_inv j := Subtype.ext (e.apply_symm_apply _)

def grouping (f : I → C) (g : J → C) :
    {e : I ≃ J // g ∘ e = f} ≃ (∀ c, Bin f c ≃ Bin g c) where
  toFun e := toBins e.1 e.2
  invFun a := ⟨fromBins a,fromBins_comp a⟩
  left_inv e := by apply Subtype.ext; ext i; rfl
  right_inv a := by
    funext c
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    rfl
end

def ways (h : C → ℕ) := ∏ c, (h c).factorial

theorem ways_pos (h : C → ℕ) : 0 < ways h :=
  prod_pos fun _ _ => Nat.factorial_pos _

theorem grouping_card (f : I → C) (g : J → C) :
    Fintype.card {e : I ≃ J // g ∘ e = f} =
      if hist f = hist g then ways (hist g) else 0 := by
  split
  · rename_i h
    rw [Fintype.card_congr (grouping f g),Fintype.card_pi,← h]
    exact prod_congr rfl fun c _ => Fintype.card_equiv (Fintype.equivOfCardEq
      (show Fintype.card (Bin f c) = Fintype.card (Bin g c) from congrFun h c))
  · rename_i h
    exact Fintype.card_eq_zero_iff.mpr ⟨fun e => h (e.2 ▸ hist_comp g e.1)⟩

theorem shuffle (g : J → C) (F : (I → C) → ℝ) :
    (∑ e : I ≃ J, F (g ∘ e)) =
      (∑ f : I → C, if hist f = hist g then F f else 0) * ways (hist g) := by
  rw [← Equiv.sum_comp (Equiv.sigmaFiberEquiv (fun e : I ≃ J => g ∘ e))
    (fun e => F (g ∘ e)),Fintype.sum_sigma,sum_mul]
  refine sum_congr rfl fun f _ => ?_
  have h (e : {e : I ≃ J // g ∘ e = f}) : g ∘ e.1 = f := e.2
  simp only [Equiv.sigmaFiberEquiv,Equiv.coe_fn_mk,h,sum_const,card_univ,
    nsmul_eq_mul,grouping_card]
  split <;> simp [mul_comm]

def atom (a : C → ℝ) (s : ℕ) (h : C → ℕ) :=
  (s.factorial:ℝ) / ways h * ∏ c, a c ^ h c

theorem atom_nonneg {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) (s : ℕ) (h : C → ℕ) :
    0 ≤ atom a s h := by
  unfold atom
  exact mul_nonneg (by positivity) (prod_nonneg fun c _ => pow_nonneg (ha c) _)

theorem mass_eq (g : I → C) (a : C → ℝ) :
    (∑ f : I → C, if hist f = hist g then ∏ i, a (f i) else 0) =
      atom a (Fintype.card I) (hist g) := by
  have hp : (0:ℝ) < ways (hist g) := by exact_mod_cast ways_pos _
  have hf := shuffle (I := I) g (fun f => ∏ i, a (f i))
  have he (e : I ≃ I) : ∏ i, a ((g ∘ e) i) = ∏ c, a c ^ hist g c := by
    rw [hist_prod (g ∘ e) a,hist_comp]
  simp only [he,sum_const,card_univ,nsmul_eq_mul,Fintype.card_equiv (Equiv.refl I)] at hf
  rw [atom,div_mul_eq_mul_div,eq_div_iff hp.ne']
  exact hf.symm

theorem mass_le (I : Type) [Fintype I] {a : C → ℝ} (ha : ∀ c, 0 ≤ a c) (h : C → ℕ) :
    (∑ f : I → C, if hist f = h then ∏ i, a (f i) else 0) ≤
      atom a (Fintype.card I) h := by
  by_cases hw : ∃ f : I → C, hist f = h
  · obtain ⟨g,rfl⟩ := hw
    exact (mass_eq g a).le
  · push Not at hw
    simpa only [ite_eq_right (hw _),sum_const_zero] using
      atom_nonneg ha (Fintype.card I) h

end GraphClustering.PairCount
end
