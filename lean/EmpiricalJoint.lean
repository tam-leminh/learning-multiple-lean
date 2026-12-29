module

public import EmpiricalStars
public import PathMatrixFit

/-! The two-centre identity with test functions of both labels. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree
open scoped Topology ContDiff Classical
namespace GraphClustering.Empirical

variable {n ℓ : ℕ} {η : Param ℓ} {τ δ R C : ℝ} {s t : ℂ}
variable {i j : Fin n} {x : Fin n → Label ℓ} {u v : Label ℓ}
variable {f g : Label ℓ → ℝ} {k l : ℕ}
open GraphClustering.Path


def world (η : Param ℓ) (τ : ℝ) (i j : Fin n) (f g : Label ℓ → ℝ)
    (y : Outcome n ℓ) := weight η τ y * (f (y.1 i) * g (y.1 j))

def base (η : Param ℓ) (f g : Label ℓ → ℝ) (p : Label ℓ × Label ℓ) :=
  labelWeight η p.1 * labelWeight η p.2 * (f p.1 * g p.2)

theorem pgf (η : Param ℓ) (τ : ℝ) (h : i ≠ j) (f g : Label ℓ → ℝ) (s t : ℂ) :
    ∑ y : Outcome n ℓ, world η τ i j f g y * s^(degree y.2 i) * t^(degree y.2 j) =
      ∑ p : Label ℓ × Label ℓ, base η f g p * pairGen η τ n p.1 p.2 s t := by
  let p := fun u => (labelWeight η u:ℂ)
  let F := fun u v => (↑(f u*g v):ℂ)*trial (link η τ n u v) (s*t)
  let H := fun u v w => trial (link η τ n u w) s * trial (link η τ n v w) t
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  refine Eq.trans ?_ ((stars_average p F H h).trans ?_)
  · refine sum_congr rfl fun x _ => ?_
    unfold F H p
    rw [mul_assoc, mul_assoc,← degree_pair η τ x h, mul_sum,mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp only [world,weight,Complex.ofReal_mul,Complex.ofReal_prod]
    ring
  · refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [p,F,H,star,pairGen,base,Complex.ofReal_mul]
    ring

structure Valid (η : Param ℓ) (τ R : ℝ) : Prop where
  big : 1 ≤ R
  mass : ∑ u, labelWeight η u = 1
  nonneg : ∀ u, 0 ≤ labelWeight η u
  rate : ∀ i, 0 ≤ η.2 i ∧ η.2 i ≤ R
  prob : ∀ n : ℕ, ∀ u v, 0 ≤ link η τ n u v ∧ link η τ n u v ≤ R/n
  average : ∀ n : ℕ, ∀ u, ∑ v, labelWeight η v * link η τ n u v = η.2 u.1/n

theorem label_sum (hη : InBox δ R η) : ∑ u, labelWeight η u = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,labelWeight,add_halves,hη.total]

theorem mean_link [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η) (τ : ℝ)
    (n : ℕ) (u : Label ℓ) :
    ∑ v, labelWeight η v * link η τ n u v = η.2 u.1/n := by
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ j, (η.1 j * η.2 j) * (η.2 u.1 / (mean η*n)) := by
      refine sum_congr rfl fun j _ => ?_
      cases h : u.2 <;> simp [labelWeight,link,h] <;> ring
    _ = _ := by
      rw [← sum_mul]
      change mean η * _ = _
      rw [← mul_div_assoc,mul_div_mul_left _ _ (mean_pos hδ hη).ne']

theorem valid [NeZero ℓ] {B : ℝ} (hδ : 0 < δ) (hη : InBox δ B η)
    (ht : |τ| ≤ 1) (hR : 1 ≤ R) (hB : B ≤ R) (hm : 2*B^2 ≤ R*mean η) : Valid η τ R := by
  refine ⟨hR,label_sum hη,fun u => div_nonneg (hδ.le.trans (hη.weight _)) (by norm_num),
    fun i => ⟨hδ.le.trans (hη.rate i),(hη.rate_le i).trans hB⟩,?_,mean_link hδ hη τ⟩
  intro n u v
  let a := if u.2 = v.2 then 1+τ else 1-τ
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have ha : 0 ≤ a ∧ a ≤ 2 := by unfold a; split <;> constructor <;> linarith
  have hu := hδ.le.trans (hη.rate u.1)
  have hv := hδ.le.trans (hη.rate v.1)
  have hb := hu.trans (hη.rate_le _)
  have hp := mean_pos hδ hη
  rw [link,div_mul_eq_div_div]
  refine ⟨div_nonneg (div_nonneg (mul_nonneg (mul_nonneg hu hv) ha.1) hp.le)
    (Nat.cast_nonneg _),div_le_div_of_nonneg_right ((div_le_iff₀ hp).mpr ?_) (Nat.cast_nonneg _)⟩
  refine le_trans ?_ hm
  rw [mul_comm (2:ℝ),sq]
  exact mul_le_mul (mul_le_mul (hη.rate_le _) (hη.rate_le _) hv hb) ha.2 ha.1 (by positivity)

end GraphClustering.Empirical
end
