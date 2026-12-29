module

public import PathMatrixEdge
public import PathMatrixControl
public import ProfilePositive
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! The graph and profile definitions shared with Lemmas 17 and 19. -/

@[expose] public section
open Matrix
open scoped RealInnerProductSpace
namespace GraphClustering.Path
noncomputable section

variable {n ℓ : ℕ}

/-- Only the strictly upper triangle carries edge indicators. -/
def Upper (g : Degree.Graph n) : Prop := ∀ v w, g (v,w) = true → v < w

theorem graph_support (η : Degree.Param ℓ) (τ : ℝ) (x : Fin n → Degree.Label ℓ)
    (g : Degree.Graph n)
    (hp : (∏ e, Degree.coin (Degree.edgeRate η τ x e) (g e)) ≠ 0) : Upper g := by
  intro v w hv
  by_contra h
  apply hp
  apply Finset.prod_eq_zero (Finset.mem_univ (v,w))
  simp [Degree.edgeRate, Degree.coin, hv, h]

/-- The auxiliary propensity is y_J / D at the fitted degree parameter. -/
def fromGraph (η : Degree.Param ℓ) (g : Degree.Graph n) (J : Fin n → Fin ℓ) : Data n where
  A := Matrix.of fun v w => bit (g (v,w)) + bit (g (w,v))
  D := Degree.mean η
  aux := fun v => η.2 (J v) / Degree.mean η
  symm := by
    ext v w
    exact add_comm _ _

theorem fromGraph_loopless {g : Degree.Graph n} (h : Upper g)
    (η : Degree.Param ℓ) (J : Fin n → Fin ℓ) (v : Fin n) :
    (fromGraph η g J).A v v = 0 := by
  have he : g (v,v) ≠ true := fun e => lt_irrefl v (h v v e)
  simp [fromGraph, bit, he]

theorem fromGraph_degree {g : Degree.Graph n} (h : Upper g)
    (η : Degree.Param ℓ) (J : Fin n → Fin ℓ) (i : Fin n) :
    degree (fromGraph η g J) i = Degree.degree g i := by
  let a (v w : Fin n) : ℕ := if g (v,w) then 1 else 0
  have hsum : Degree.degree g i = ∑ j, (a i j + a j i) := by
    unfold Degree.degree Degree.Edge
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ v : Fin n, ∑ w : Fin n, ((if v = i then a v w else 0) +
          (if w = i then a v w else 0)) := by
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
        by_cases he : g (v,w) = true
        · obtain hv := h v w he
          simp only [a, he, ite_true, and_true]
          split_ifs <;> omega
        · simp [a, he]
      _ = _ := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          simp
        · simp
  rw [hsum, degree]
  have ht := Finset.sum_boole (R := ℕ) (fun w => (fromGraph η g J).A i w = 1) Finset.univ
  simp only [Nat.cast_id] at ht
  rw [← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : g (i,j) = true
  · have hji : g (j,i) ≠ true := fun e => (h i j hij).not_gt (h j i e)
    simp [a, fromGraph, bit, hij, hji]
  · by_cases hji : g (j,i) = true <;> simp [a, fromGraph, bit, hij, hji]

def fromTriple (η : Degree.Param ℓ) (e : Degree.Triple ℓ) : Candidate where
  g := Degree.avg η e.1
  h := Degree.avg η e.2.1
  t := e.2.2

/-- The common Hilbert space of countably many coordinates used in (35). -/
abbrev Space := lp (fun _ : Degree.Coord => ℝ) 2

def coordinate (η : Degree.Param ℓ) (e : Candidate) : Degree.Coord → ℝ
  | .inl k => Real.sqrt (Degree.mass η k) * e.g k
  | .inr (a,k,l) =>
    Real.sqrt (Degree.mean η * Degree.cg η ^ a) * e.t ^ (a + 1) *
      Real.sqrt (Degree.sizeMass η k * Degree.sizeMass η l) * e.h k * e.h l

theorem coordinate_eq (η : Degree.Param ℓ) (e : Degree.Triple ℓ) :
    coordinate η (fromTriple η e) = Degree.raw η e := by
  ext i
  cases i <;> rfl

def lift (r : Degree.Coord → ℝ) (h : Summable fun i => r i ^ 2) : Space :=
  ⟨r, memℓp_gen (by simpa [Real.norm_eq_abs] using h)⟩

theorem lift_inner {r s : Degree.Coord → ℝ} (h : Summable fun i => r i ^ 2)
    (h' : Summable fun i => s i ^ 2) :
    ⟪lift r h, lift s h'⟫ = ∑' i, r i * s i := by
  rw [lp.inner_eq_tsum]
  exact tsum_congr fun i => by simp [lift, mul_comm]

theorem lift_norm {r : Degree.Coord → ℝ} (h : Summable fun i => r i ^ 2) :
    ‖lift r h‖ = Real.sqrt (∑' i, r i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (lift r h)), ← real_inner_self_eq_norm_sq, lift_inner]
  simp only [sq]

variable [NeZero ℓ] {δ R τ B : ℝ} {η : Degree.Param ℓ} {e : Degree.Triple ℓ}

theorem summable_admissible (hδ : 0 < δ) (hη : Degree.InBox δ R η) (hB : B < 1)
    (he : Degree.Admissible η τ B e) : Summable fun i => Degree.raw η e i ^ 2 := by
  simpa only [sq] using (Degree.rawProduct_hasSum hδ hη hB he he).summable

omit [NeZero ℓ] in
theorem profile_lift (h : Summable fun i => Degree.raw η e i ^ 2) (i : Degree.Coord) :
    profile (lift (Degree.raw η e) h) i = Degree.profile η e i := by
  rw [profile, lift_norm]
  simp [lift, Degree.profile, Degree.rawNorm, div_eq_mul_inv, mul_comm]

end
end GraphClustering.Path

