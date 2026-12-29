module

public import ProbeTrace

/-! Positive eigenvalues and the weighted feature operator for the singular-vector bound. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter Real InnerProductSpace ContinuousLinearMap
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
open GraphClustering.Probe
namespace GraphClustering.Spike

variable {n p : ℕ}


/-- A nonnegative spectrum in a specified orthonormal basis. -/
structure Spectrum (n : ℕ) where
  b : OrthonormalBasis (Fin n) ℝ (E n)
  c : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ c i

def spectral (b : OrthonormalBasis (Fin n) ℝ (E n)) (v : Fin n → ℝ) : Op n :=
  ∑ i, v i • rankOne ℝ (b i) (b i)

theorem diagonal_spectral (b : OrthonormalBasis (Fin n) ℝ (E n)) (v : Fin n → ℝ) :
    Diagonal (spectral b v) b v := by
  intro i
  unfold spectral
  simp only [sum_apply,smul_apply,rankOne_apply]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · rw [real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow,one_smul]
  · intro j _ hji
    rw [b.orthonormal.inner_eq_zero hji,zero_smul,smul_zero]

/-- The positive part of a symmetric matrix, including its diagonalizing basis. -/
def positive (K : Op n) : Spectrum n :=
  if h : Probe.Sym K then
    let b := (diagonalize h).choose
    let e := (diagonalize h).choose_spec.choose
    ⟨b, fun i => max (e i) 0, fun _ => le_max_right ..⟩
  else ⟨EuclideanSpace.basisFun _ _,fun _ => 0,fun _ => le_rfl⟩

theorem positive_spec {K : Op n} (h : Probe.Sym K) :
    ∃ e, Diagonal K (positive K).b e ∧ ∀ i, (positive K).c i = max (e i) 0 := by
  rw [positive,dite_eq_left h]
  exact ⟨_,(diagonalize h).choose_spec.choose_spec,fun _ => rfl⟩

namespace Spectrum

variable (d : Spectrum n) (s : ℝ)

def C := spectral d.b d.c

/-- Eigenvalue of the weight C (I + s C)⁻¹. -/
def omega (i : Fin n) := d.c i / (1 + s * d.c i)

/-- The positive square root of the weight. -/
def J := spectral d.b (fun i => √(d.omega s i))

def edge (p : ℕ) := (p:ℝ)/n/s + tr d.C/n

def weighted (Y : Rect n p) := (√(n:ℝ))⁻¹ • ((d.J s).comp Y)

theorem diag_C : Diagonal d.C d.b d.c := diagonal_spectral _ _

theorem diag_J : Diagonal (d.J s) d.b (fun i => √(d.omega s i)) := diagonal_spectral _ _

theorem C_trace : tr d.C = ∑ i, d.c i := d.diag_C.trace

theorem C_second : tr (d.C^2) = ∑ i, (d.c i)^2 := (d.diag_C.pow 2).trace

theorem C_form (a : E n) : ⟪a,d.C a⟫ = ∑ i, d.c i * ⟪d.b i,a⟫^2 := d.diag_C.form a

theorem C_trace_nonneg : 0 ≤ tr d.C := d.C_trace.symm ▸ sum_nonneg (fun i _ => d.nonneg i)

theorem C_trace_le {L : ℝ} (h : ∀ i, d.c i ≤ L) : tr d.C ≤ n*L := by
  rw [d.C_trace]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

variable {s}

theorem omega_nonneg (hs : 0 ≤ s) (i : Fin n) : 0 ≤ d.omega s i := by
  have h := d.nonneg i
  unfold omega
  positivity

theorem omega_le (hs : 0 ≤ s) (i : Fin n) : d.omega s i ≤ d.c i :=
  div_le_self (d.nonneg i) (le_add_of_nonneg_right (mul_nonneg hs (d.nonneg i)))

theorem omega_cancel (hs : 0 ≤ s) (i : Fin n) :
    d.omega s i * (1 + s * d.c i) = d.c i := by
  have h := d.nonneg i
  exact div_mul_cancel₀ _ (by positivity)

theorem J_norm {L : ℝ} (hs : 0 ≤ s) (hL : 1 ≤ L) (h : ∀ i, d.c i ≤ L) :
    ‖d.J s‖ ≤ L := by
  have hl : 0 ≤ L := le_trans zero_le_one hL
  apply (d.diag_J s).opBound hl
  intro i
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_left hl]
  exact ((d.omega_le hs i).trans (h i)).trans (by nlinarith)

theorem J_square (hs : 0 ≤ s) :
    Diagonal ((d.J s)^2) d.b (d.omega s) := by
  simpa only [fun i => Real.sq_sqrt (d.omega_nonneg hs i)] using (d.diag_J s).pow 2

/-- The spectral construction realizes exactly the proposed matrix weight. -/
theorem J_weight (hs : 0 ≤ s) :
    (d.J s)^2 = d.C * Ring.inverse (1 + s • d.C) := by
  have hu : IsUnit (1 + s • d.C) := by
    apply pos_unit
    intro x
    rw [add_apply,one_eval,smul_apply,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_smul_right,d.C_form]
    exact le_add_of_nonneg_right (mul_nonneg hs (sum_nonneg
      (fun i _ => mul_nonneg (d.nonneg i) (sq_nonneg _))))
  have hh : (d.J s)^2 * (1 + s • d.C) = d.C := by
    ext1 x
    rw [← d.b.sum_repr x,map_sum,map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,map_smul,mul_eval,add_apply,one_eval,smul_apply,d.diag_C,
      smul_smul]
    rw [show d.b i + (s*d.c i) • d.b i = (1+s*d.c i) • d.b i by rw [add_smul,one_smul],
      map_smul,d.J_square hs,smul_smul _ (d.omega s i),mul_comm (1 + _),d.omega_cancel hs]
  exact (show (d.J s)^2 = ((d.J s)^2 * (1 + s • d.C)) * Ring.inverse (1 + s • d.C)
    by rw [mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]).trans (by rw [hh])

theorem J_trace (hs : 0 ≤ s) (R : Op n) :
    tr (d.J s * (R * d.J s)) = ∑ i, d.omega s i * ⟪d.b i,R (d.b i)⟫ := by
  rw [tr_basis _ d.b]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_eval,mul_eval,← sym_inner (d.diag_J s).sym,d.diag_J s,map_smul,
    real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
    Real.sq_sqrt (d.omega_nonneg hs i)]

theorem J_coordinate (hs : 0 ≤ s) (a : E n) (i : Fin n) :
    ⟪d.b i,d.J s a⟫^2 = d.omega s i * ⟪d.b i,a⟫^2 := by
  rw [← sym_inner (d.diag_J s).sym,d.diag_J s,real_inner_smul_left,mul_pow,
    Real.sq_sqrt (d.omega_nonneg hs i)]

end Spectrum

variable {K : Op n}

theorem positive_le (h : Probe.Sym K) (i : Fin n) : (positive K).c i ≤ ‖K‖ := by
  obtain ⟨e,he,hp⟩ := positive_spec h
  rw [hp]
  exact max_le ((le_abs_self _).trans (he.bound i)) (norm_nonneg _)

theorem positive_form (h : Probe.Sym K) (a : E n) :
    ⟪a,K a⟫ ≤ ⟪a,(positive K).C a⟫ := by
  obtain ⟨e,he,hp⟩ := positive_spec h
  rw [he.form,Spectrum.C_form]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [hp]
  exact le_max_left ..

theorem positive_second (h : Probe.Sym K) :
    tr ((positive K).C^2) ≤ tr (K^2) := by
  obtain ⟨e,he,hp⟩ := positive_spec h
  rw [Spectrum.C_second,(he.pow 2).trace]
  refine sum_le_sum fun i _ => sq_le_sq.mpr ?_
  rw [abs_of_nonneg ((positive K).nonneg _),hp]
  exact max_le (le_abs_self _) (abs_nonneg _)

end GraphClustering.Spike
end
