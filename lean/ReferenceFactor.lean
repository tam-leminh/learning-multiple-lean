module

public import ReferenceLaw
public import EmpiricalSigns

/-! Separating present edges and the posterior factors in the graph likelihood. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.PairCount GraphClustering.Pressure
open scoped Topology Classical ENNReal
namespace GraphClustering.Reference

variable {n m ℓ : ℕ} {g g' : Graph n} {d : Fin n → ℕ}
variable {δ R : ℝ} {η : Param ℓ}
open GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Empirical
variable {P Q : Population ℓ} {x : Fin n → Label ℓ} {τ K L B : ℝ}


def rates (η : Param ℓ) (x : Fin n → Label ℓ) (i : Fin n) := η.2 (x i).1

def rateSum (η : Param ℓ) (x : Fin n → Label ℓ) := ∑ i, rates η x i

def absent (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) :=
  ∏ e, if g e then 1 else 1 - edgeRate η τ x e

theorem interaction_eq (τ : ℝ) (i j : Bool) :
    (if i = j then 1 + τ else 1 - τ) = edge τ i j := by
  cases i <;> cases j <;> simp [edge,bit,sub_eq_add_neg]

theorem factors_present (hg : Path.Upper g) (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) :
    (∏ e : Present g, edgeRate η τ x e.1) =
      ((∏ i, rates η x i ^ degree g i) * edgeProd τ (marks x) g) /
        (mean η * n)^count g := by
  rw [degree_prod hg,edgeProd,← prod_mul_distrib,count,← card_univ,
    ← prod_const,← prod_div_distrib]
  exact prod_congr rfl fun e _ => by
    rw [edgeRate,ite_eq_left (upper_edge hg e),interaction_eq]
    rfl

theorem coin_factor (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) :
    ∏ e, coin (edgeRate η τ x e) (g e) =
      (∏ e : Present g, edgeRate η τ x e.1) * absent η τ x g := by
  have hu : ∀ e : Edge n, e ∈ univ.filter (fun e => g e = true) ↔ g e = true := by simp
  rw [← prod_subtype _ hu (edgeRate η τ x),prod_filter,absent,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  cases g e <;> simp [coin]

theorem posterior_cancel [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (d : Fin n → ℕ) (x : Fin n → Label ℓ) :
    productMass η d * ways d * postWeight η d x * exp (rateSum η x) =
      (∏ i, labelWeight η (x i)) * ∏ i, rates η x i ^ d i := by
  rw [productMass,ways,Nat.cast_prod,postWeight,rateSum,exp_sum,
    ← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [baseWeight,posterior,phi,rates,labelWeight,exp_neg]
  have hm := mass_pos hδ hη (d i)
  field_simp

def matchings (m : ℕ) : ℝ := ((2*m).factorial:ℝ) / (m.factorial * 2^m)

theorem factorial_cancel [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (hg : Path.Upper g) :
    graphProb η g * (normalizer η n).toReal * matchings (count g) =
      productMass η (degree g) * ways (degree g) := by
  rw [graphProb,pairs_degree hg,simpleAvg_count hg rfl,mul_right_comm (dProb _ _),
    dProb_eq hδ hη (degree_even hg),matchings,← degree_order hg]
  field_simp

def auxiliary (η : Param ℓ) (g : Graph n) (a : Fin n → Fin ℓ) :=
  ∏ i, posterior η (degree g i) (a i)

def ratio (η : Param ℓ) (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) :=
  (normalizer η n).toReal * matchings (count g) *
    (exp (rateSum η x) * absent η τ x g) / (mean η * n)^count g

theorem graph_factor [NeZero ℓ] (hδ : 0 < δ) (hη : InBox δ R η)
    (τ : ℝ) (x : Fin n → Label ℓ) (g : Graph n) (a : Fin n → Fin ℓ) :
    Path.jointMass η τ x g a =
      graphProb η g * auxiliary η g a * postWeight η (degree g) x *
        (ratio η τ x g * edgeProd τ (marks x) g) := by
  by_cases hg : Path.Upper g
  · rw [Path.jointMass,coin_factor,factors_present hg,ratio,auxiliary]
    have hh := posterior_cancel hδ hη (degree g) x
    rw [← factorial_cancel hδ hη hg] at hh
    rw [show ∀ a b c d e : ℝ, a * (b * e / c * d) = (a * b) * (e / c * d) by
      intros; ring,← hh]
    ring
  · have hz := not_imp_comm.mp (Path.graph_support η τ x g) hg
    simp only [Path.jointMass,hz,graphProb,simpleAvg_zero (g := g)
      (fun hc => hg hc.1),mul_zero,zero_mul]

end GraphClustering.Reference
end
