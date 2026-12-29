module

public import UniformRidge
public import CycleComputeReciprocal

/-! An explicit nine-variable coefficient table for the reciprocal trace factor. -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Real
open scoped ENNReal Topology Classical
namespace GraphClustering.Cycle.Compute

open Finset Matrix

abbrev FeatureRow (k : ℕ) := (Feature → Fin (k+1)) → ℝ


def readRow {k : ℕ} (u : FeatureRow k) (x : Feature → ℝ) : ℝ :=
  ∑ z, u z * (node z ⬝ᵥ x)^k

def advanceSq {k : ℕ} (u : FeatureRow k) : FeatureRow (k+2) :=
  fun z => ∑ a : Bool, ∑ b : Bool,
    advance (advance u (some (true,a,b))) (some (false,a,b)) z

def nextFeature {k : ℕ} (u : FeatureRow k) (v : FeatureRow (k+1)) : FeatureRow (k+2) :=
  fun z => (advance v none z - advanceSq u z)/((k:ℝ)+2)

/-- The two previous tables are kept between stages. The initial row has
one entry, the constant polynomial one. -/
def featureRows : (k : ℕ) → FeatureRow k × FeatureRow (k+1)
  | 0 => (fun _ => 1,advance (k := 0) (fun _ => 1) none)
  | k+1 =>
    let t := featureRows k
    (t.2,nextFeature t.1 t.2)

def featureWeights (k : ℕ) : FeatureRow k := (featureRows k).1

theorem readRow_advance {k : ℕ} (u : FeatureRow k) (i : Feature) (x : Feature → ℝ) :
    readRow (advance u i) x = x i * readRow u x := advance_eval u i x

theorem readRow_sq {k : ℕ} (u : FeatureRow k) (x : Feature → ℝ) :
    readRow (advanceSq u) x = featureSq x * readRow u x := by
  simp only [advanceSq,readRow,sum_mul]
  rw [sum_comm]
  unfold featureSq
  simp only [sum_mul]
  refine sum_congr rfl (fun a _ => ?_)
  rw [sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  rw [advance_eval,advance_eval,mul_assoc]

theorem readRow_next {k : ℕ} (u : FeatureRow k) (v : FeatureRow (k+1)) (x : Feature → ℝ) :
    readRow (nextFeature u v) x =
      ((k:ℝ)+2)⁻¹ * (x none * readRow v x - featureSq x * readRow u x) := by
  rw [← readRow_sq,← readRow_advance]
  simp only [readRow,nextFeature,div_mul_eq_mul_div,← sum_div,sub_mul,sum_sub_distrib]
  rw [div_eq_inv_mul]

theorem featureRows_eq (k : ℕ) (x : Feature → ℝ) :
    readRow (featureRows k).1 x = featureW k x ∧
      readRow (featureRows k).2 x = featureW (k+1) x := by
  induction k with
  | zero =>
    have h : readRow (k := 0) (fun _ => 1) x = 1 := by
      simp [readRow]
    simp only [featureRows,readRow_advance,h,featureW,mul_one, and_self]
  | succ k ih =>
    rw [featureRows]
    exact ⟨ih.2,by rw [readRow_next,ih.1,ih.2]; rw [featureW]⟩

theorem featureWeights_eq (k : ℕ) (x : Feature → ℝ) :
    featureW k x = ∑ z, featureWeights k z * (node z ⬝ᵥ x)^k :=
  (featureRows_eq k x).1.symm

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- An explicit replacement for the existential ridge decomposition in
the reciprocal at every order, including zero. -/
theorem W_den_table (H : Matrix ι ι ℝ) (hH : H.IsSymm) (y : ι × κ → ℝ) (k : ℕ) :
    W y (den κ H k) = ∑ z, (featureWeights k z * k.factorial) *
      mg (pairCov κ H) (pairQ (noiseMatrix y) (node z)) k :=
  W_den H hH y k (featureWeights k) (featureWeights_eq k)

end GraphClustering.Cycle.Compute
end
