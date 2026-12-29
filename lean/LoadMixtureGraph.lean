module

public import LoadCurveDeriv

/-! The propensity-only reference graph and its two-copy likelihood product. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open PairCount

variable {ℓ n : ℕ} {P : Population ℓ} {K : ℝ}

abbrev Spins (n : ℕ) := Fin n → Bool

def fair (n : ℕ) : ℝ := (1/2)^n

theorem fair_pos (n : ℕ) : 0 < fair n := by unfold fair; positivity

theorem fair_sum (n : ℕ) : ∑ _ : Spins n, fair n = 1 := by
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat,fair,← mul_pow]
  norm_num

def labels (x : Types ℓ n) (z : Spins n) : Fin n → Label ℓ := fun i => (x i,z i)

def overlap (z v : Spins n) : Spins n := fun i => z i == v i

theorem overlap_bit (z v : Spins n) (i : Fin n) :
    bit (overlap z v i) = bit (z i) * bit (v i) := by
  unfold overlap
  cases z i <;> cases v i <;> norm_num [bit]

theorem overlap_avg (F : Spins n → ℝ) :
    (∑ z : Spins n, ∑ v : Spins n, fair n * fair n * F (overlap z v)) =
      ∑ w : Spins n, fair n * F w := by
  have hh (z : Spins n) : Function.Involutive (overlap z) := by
    intro v
    ext i
    unfold overlap
    cases z i <;> cases v i <;> rfl
  have hsum (z : Spins n) : ∑ v, F (overlap z v) = ∑ v, F v :=
    Fintype.sum_bijective _ (hh z).bijective _ _ fun _ => rfl
  calc
    _ = ∑ _z : Spins n, fair n * (∑ v, fair n * F v) := by
      refine sum_congr rfl fun z _ => ?_
      rw [← mul_sum,hsum,← mul_sum,mul_assoc]
    _ = _ := by rw [← sum_mul,fair_sum,one_mul]

def rates (P : Population ℓ) (x : Types ℓ n) (e : Edge n) : ℝ :=
  if e.1 < e.2 then P.D * P.a (x e.1) * P.a (x e.2) / n else 0

def mass (P : Population ℓ) (x : Types ℓ n) (g : Graph n) : ℝ :=
  ∏ e, coin (rates P x e) (g e)

def link (r t : ℝ) (b : Bool) := if b then 1+t else 1-r/(1-r)*t

def ratio (P : Population ℓ) (x : Types ℓ n) (z : Spins n) (g : Graph n) : ℝ :=
  ∏ e : Edge n, link (rates P x e) (P.τ * bit (z e.1) * bit (z e.2)) (g e)

def boost (P : Population ℓ) (x : Types ℓ n) (e : Edge n) :=
  P.τ^2 * rates P x e / (1-rates P x e)

def spinProd (t : Edge n → ℝ) (z : Spins n) :=
  ∏ e, (1 + t e * bit (z e.1) * bit (z e.2))

structure Sparse (P : Population ℓ) (n : ℕ) (K : ℝ) : Prop where
  hn : 0 < n
  hk : 0 < K
  bound : ∀ i j, P.D * P.a i * P.a j ≤ K
  large : 2 * K ≤ n

theorem sparse_eventually (P : Population ℓ) :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, Sparse P n K := by
  have he : ∀ᶠ K : ℝ in atTop, ∀ i j, P.D * P.a i * P.a j ≤ K :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨K,hk,hb⟩ := ((eventually_gt_atTop 0).and he).exists
  refine ⟨K,?_⟩
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (2*K))] with n hn hn'
  exact ⟨hn,hk,hb,hn'⟩

theorem Sparse.range (h : Sparse P n K) (x : Types ℓ n) (e : Edge n) :
    0 ≤ rates P x e ∧ rates P x e ≤ K/n ∧ rates P x e ≤ 1/2 := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast h.hn
  have hr : 0 ≤ rates P x e ∧ rates P x e ≤ K/n := by
    unfold rates
    split
    · exact ⟨div_nonneg (mul_pos (mul_pos P.degree_pos (P.propensity _))
        (P.propensity _)).le hn.le, div_le_div_of_nonneg_right (h.bound _ _) hn.le⟩
    · exact ⟨le_rfl,div_nonneg h.hk.le hn.le⟩
  exact ⟨hr.1,hr.2,hr.2.trans ((div_le_iff₀ hn).mpr (by linarith [h.large]))⟩

theorem Sparse.mass_nonneg (h : Sparse P n K) (x : Types ℓ n) (g : Graph n) :
    0 ≤ mass P x g := by
  refine prod_nonneg fun e _ => ?_
  obtain ⟨h1,_,h2⟩ := h.range x e
  unfold coin
  split <;> linarith

theorem mass_sum (P : Population ℓ) (x : Types ℓ n) : ∑ g, mass P x g = 1 :=
  product_total (w := fun e => coin (rates P x e)) (fun _ => coin_total _)

theorem Sparse.ratio_nonneg (h : Sparse P n K) (x : Types ℓ n) (z : Spins n)
    (g : Graph n) : 0 ≤ ratio P x z g := by
  refine prod_nonneg fun e _ => ?_
  obtain ⟨h1,_,h2⟩ := h.range x e
  have ht : |P.τ * bit (z e.1) * bit (z e.2)| ≤ 1 := by
    simpa only [abs_mul,abs_bit,mul_one] using P.interaction.le
  have hd : 0 < 1 - rates P x e := by linarith
  have hd' : rates P x e / (1-rates P x e) ≤ 1 := div_le_one_of_le₀ (by linarith) hd.le
  unfold link
  split
  · linarith [(abs_le.mp ht).1]
  exact sub_nonneg.mpr ((mul_le_of_le_one_right (div_nonneg h1 hd.le) (abs_le.mp ht).2).trans hd')

theorem Sparse.mass_ratio (h : Sparse P n K) (x : Types ℓ n) (z : Spins n) (g : Graph n) :
    mass P x g * ratio P x z g = ∏ e, coin (edgeRate P.η P.τ (labels x z) e) (g e) := by
  rw [mass,ratio,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  have hd : 0 < 1 - rates P x e := by linarith [(h.range x e).2.2]
  have he : edgeRate P.η P.τ (labels x z) e =
      rates P x e * (1+P.τ*bit (z e.1)*bit (z e.2)) := by
    rcases e with ⟨i,j⟩
    by_cases hij : i < j
    · rw [P.edge_probability _ hij]
      simp only [rates,ite_eq_left hij,labels,bit,sign]
      rfl
    · simp only [edgeRate,rates,ite_eq_right hij,zero_mul]
  rw [he]
  unfold coin link
  split
  · rfl
  field_simp
  ring

theorem Sparse.ratio_sum (h : Sparse P n K) (x : Types ℓ n) (z : Spins n) :
    ∑ g, mass P x g * ratio P x z g = 1 := by
  simp_rw [h.mass_ratio]
  exact product_total (w := fun e => coin (edgeRate P.η P.τ (labels x z) e))
    (fun _ => coin_total _)

theorem Sparse.boost_nonneg (h : Sparse P n K) (x : Types ℓ n) (e : Edge n) :
    0 ≤ boost P x e :=
  div_nonneg (mul_nonneg (sq_nonneg _) (h.range x e).1) (by linarith [(h.range x e).2.2])

theorem Sparse.ratio_pair (h : Sparse P n K) (x : Types ℓ n) (z v : Spins n) :
    (∑ g, mass P x g * (ratio P x z g * ratio P x v g)) = spinProd (boost P x) (overlap z v) := by
  let w (e : Edge n) (b : Bool) := coin (rates P x e) b *
    (link (rates P x e) (P.τ * bit (z e.1) * bit (z e.2)) b *
      link (rates P x e) (P.τ * bit (v e.1) * bit (v e.2)) b)
  simp only [mass,ratio,← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) w]
  refine prod_congr rfl fun e _ => ?_
  have hd : 0 < 1 - rates P x e := by linarith [(h.range x e).2.2]
  simp only [Fintype.sum_bool,w,coin,link,boost,overlap_bit,ite_true,Bool.false_eq_true,ite_false]
  field_simp
  ring

end GraphClustering.LoadingPath
end

