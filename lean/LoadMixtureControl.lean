module

public import LoadMixturePairs
public import LoadInflated

/-! Uniform Gram control on typical propensities and directions. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology ENNReal RealInnerProductSpace Classical
namespace GraphClustering.LoadingPath

open ProbabilityTheory Probe Angular

variable {ℓ n p : ℕ} {P : Population ℓ} {K δ u C : ℝ}

def avgSq (P : Population ℓ) := ∑ i, P.π i * (P.a i)^2

def Typical (P : Population ℓ) (δ : ℝ) (x : Types ℓ n) :=
  (∑ i, P.a (x i)) ≤ (1+δ)*n ∧ (∑ i, P.a (x i)^2) ≤ (avgSq P+δ)*n

def retain (P : Population ℓ) (δ : ℝ) (x : Types ℓ n) (p : ℕ) : Set (E p) :=
  {w | Typical P δ x ∧ ‖w‖^2 ≤ (1+δ)*p}

theorem compact_retain (P : Population ℓ) (δ : ℝ) (x : Types ℓ n) (p : ℕ) :
    IsCompact (retain P δ x p) := by
  have hc : IsClosed (retain P δ x p) :=
    (isClosed_const (p := Typical P δ x)).inter
      (isClosed_le (show Continuous (fun w : E p => ‖w‖^2) by fun_prop)
        (continuous_const (y := (1+δ)*p)))
  refine (isCompact_closedBall (0:E p) (√((1+δ)*p))).of_isClosed_subset hc ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  exact Real.le_sqrt_of_sq_le hw.2

structure Inflation (P : Population ℓ) (u δ C : ℝ) : Prop where
  low : 1/3 < u
  high : u < 1/2
  tolerance : 0 < δ
  pos : 0 < C
  bound : ∀ {n p : ℕ}, 0 < n → 0 < p → ∀ x : Types ℓ n, ∀ w ∈ retain P δ x p,
    Integrable (fun v => signKernel (P.a ∘ x) (P.D * P.τ^2) u
      (Angular.coeff n P.ν P.ν w v)) (stdGaussian (E p)) ∧
    (∫ v, signKernel (P.a ∘ x) (P.D * P.τ^2) u (Angular.coeff n P.ν P.ν w v)
      ∂stdGaussian (E p)) ≤ C

theorem Calibrated.inflation [NeZero ℓ] (h : Calibrated P) : ∃ u δ C, Inflation P u δ C := by
  have hr : 0 < P.D * P.τ^2 := mul_pos P.degree_pos (sq_pos_of_ne_zero h.1)
  have ha : 0 < avgSq P :=
    sum_pos (fun i _ => mul_pos (P.positive i) (sq_pos_of_pos (P.propensity i))) univ_nonempty
  obtain ⟨u,δ,C,hu,hu',hd,hc,hb⟩ := inflated_bound hr P.strength ha h.2.1 h.2.2
  exact ⟨u,δ,C,hu,hu',hd,hc,fun hn hp x w hw => hb hn hp (P.a ∘ x)
    (fun i => (P.propensity _).le) hw.1.1 hw.1.2 w hw.2⟩

def spKernel (P : Population ℓ) (x : Types ℓ n) (w : E p × E p) :=
  signsGram (boost P x) (Angular.coeff n P.ν P.ν w.1 w.2)

theorem spKernel_cont (P : Population ℓ) (x : Types ℓ n) (b c : Atoms n) :
    Continuous (fun w : E p × E p => spKernel P x w b c) := by
  unfold spKernel signsGram interaction Angular.coeff
  fun_prop

theorem gram_pair (h : Sparse P n K) {S : Set (E p)} (hS : IsCompact S)
    (x : Types ℓ n) (v w : Atoms n → ℝ) :
    Integrable (fun y => gram (spKernel P x y) v w) ((trim S).prod (trim S)) ∧
    gram (pairing (reference (mass P x) p) (block P x (trim S))) v w =
      ∫ y, gram (spKernel P x y) v w ∂(trim S).prod (trim S) := by
  have hi (b c : Atoms n) := (trim_integrable hS (spKernel_cont P x b c)).const_mul (v b*w c)
  unfold gram
  refine ⟨integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ => hi b c,?_⟩
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ fun c _ => hi b c)]
  refine sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ (fun c _ => hi b c)]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_const_mul,(block_pair h hS x b c).2]
  rfl

theorem Inflation.control (hI : Inflation P u δ C) (h : Sparse P n K) (hp : 0 < p)
    (x : Types ℓ n) :
    GramControl (reference (mass P x) p) (block P x (trim (retain P δ x p))) u
      (graphCost K * C) := by
  let S := retain P δ x p
  have hS : IsCompact S := compact_retain _ _ _ _
  refine ⟨block_nonneg h _ _,block_meas _ _ _,fun i j => (block_pair h hS x i j).1,?_,?_⟩
  · intro i j
    rw [(gram_pair h hS x _ _).2]
    exact integral_nonneg fun w => gram_positive (h.boost_nonneg x) _ _ _
  · let v := weights (n := n) (fun _ => inflated u)
    have hG := gram_pair h hS x v v
    rw [hG.2,integral_prod _ hG.1]
    calc
      _ ≤ ∫ _w, graphCost K * C ∂trim S := by
        refine integral_mono_ae hG.1.integral_prod_left (integrable_const _) ?_
        filter_upwards [ae_restrict_mem hS.measurableSet] with w hw
        let g := fun y => signKernel (P.a ∘ x) (P.D * P.τ^2) u (Angular.coeff n P.ν P.ν w y)
        obtain ⟨hi,hb⟩ := hI.bound h.hn hp x w hw
        have hcont : Continuous (fun y : E p => gram (spKernel P x (w,y)) v v) := by
          unfold gram
          refine continuous_finsetSum _ fun b _ => continuous_finsetSum _ fun c _ => ?_
          exact continuous_const.mul ((spKernel_cont P x b c).comp
            (continuous_const.prodMk continuous_id))
        have hint : Integrable (fun y => gram (spKernel P x (w,y)) v v) (trim S) :=
          hcont.continuousOn.integrableOn_compact hS
        have hdom (y : E p) : gram (spKernel P x (w,y)) v v ≤ graphCost K * g y :=
          gram_bound h hI.low.le hI.high.le x _
        have hnonneg : 0 ≤ᵐ[stdGaussian (E p)] g := Eventually.of_forall fun _ =>
          signKernel_nonneg _ _ hI.low.le hI.high.le _
        refine (integral_mono hint (hi.integrableOn.const_mul (graphCost K)) hdom).trans ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left ((setIntegral_le_integral hi hnonneg).trans hb)
          (graphCost_pos K).le
      _ ≤ _ := by
        rw [integral_const,smul_eq_mul]
        refine mul_le_of_le_one_left (mul_nonneg (graphCost_pos _).le hI.pos.le) ?_
        rw [measureReal_def,trim,Measure.restrict_apply_univ]
        exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ S))).trans_eq
          (by rw [measure_univ,ENNReal.toReal_one])

end GraphClustering.LoadingPath
end

