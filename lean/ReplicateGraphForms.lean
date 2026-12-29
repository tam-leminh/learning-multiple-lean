module

public import ReplicateProfile

/-! The second draw controls the first profile's path operator, including the two strength factors. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Degree GraphClustering.LocalLaw GraphClustering.PairTest GraphClustering.Reference GraphClustering.Probe GraphClustering.Angular GraphClustering.Likelihood
open scoped Topology NNReal ENNReal RealInnerProductSpace Classical
namespace GraphClustering.Replicate

variable {m n p : ℕ}
variable {ℓ : ℕ} {δ T K H C d ε : ℝ} {P Q : Population ℓ}
variable {U V A : Set (Vertex n ℓ)} {hU : MeasurableSet U} {hV : MeasurableSet V}
variable {B₁ B₂ D c b : ℝ} {o : Visible n ℓ} {v : Hidden n p ℓ}
variable {g : Graph n} {u : Aux n ℓ} {x : Draw n ℓ} {z : Loads n}

def graphX (x : Draw n ℓ) (z : Loads n) := (√(n:ℝ))⁻¹ • signed x z

def graphSpike (P : Population ℓ) (v : Hidden n p ℓ) :=
  spike P.ν (graphX v.2.1 v.2.2) v.1

def graphMat (P : Population ℓ) (B₂ : ℝ) (g : Graph n) (u : Aux n ℓ) :=
  Path.normalized (Path.raw (Path.fromGraph P.η g u) (Path.Basis.walkCutoff n B₂)
    (Path.fromTriple P.η P.triple))

def graphH (P : Population ℓ) (B₂ : ℝ) (o : Visible n ℓ) : Op n :=
  o.elim 0 (fun r => operator (graphMat P B₂ r.1 r.2))

def matrixEvent (P : Population ℓ) (n : ℕ) (B₁ B₂ D c : ℝ) :=
  Likelihood.mixed P n B₁ B₂ 4 (1/2) D c

def graphError (D c C : ℝ) (n : ℕ) :=
  2*(Path.signalFactor D (1/2) * (c*Path.scale n)) + 2*(C/√n)

theorem graphX_eq (x : Draw n ℓ) (z : Loads n) :
    (graphX x z).ofLp = Path.vertexSignal x z := by
  ext i
  simp only [graphX,signed,PiLp.smul_apply,smul_eq_mul,
    Path.vertexSignal,Path.signal,PairCount.bit]
  rw [Real.sqrt_div' _ (by positivity)]
  ring

theorem graphX_norm (hn : 0 < n) (x : Draw n ℓ)
    (hz : ∀ i, z i ∈ Set.Icc (0:ℝ) 2) : ‖graphX x z‖ ≤ 2 := by
  have he : ‖signed x z‖^2 ≤ n*(2:ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have ht (i : Fin n) : ‖signed x z i‖^2 ≤ 2 := by
      simp only [signed,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs,mul_pow,Real.sq_sqrt (hz i).1]
      simp [PairCount.bit,apply_ite (fun t : ℝ => t^2), (hz i).2]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => ht i))
  rw [graphX,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    inv_mul_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  linarith


variable [NeZero ℓ]

theorem graph_mixed (h : Partners P Q δ T) (hb : P.B ≤ B₁)
    (hm : ((x,g,u),z) ∈ matrixEvent Q n B₁ B₂ D c) :
    let W := graphH P B₂ (some (g,u))
    let X := graphX x z
    WeightOK W ∧
    ‖W X‖ + ‖(W^2) X‖ + tr (W^4)/n ≤ Path.momentCap D (1/2) ∧
    |Q.ν * ⟪X,W X⟫ - √(level P)*(1-gap P Q^2/2)| ≤ Path.signalFactor D (1/2) * (c*Path.scale n) := by
  have hi : Path.Basis.Eligible Q.η Q.η B₁ 4 (1/2) (Path.fromTriple P.η P.triple) := by
    rw [h.same]
    exact graph_eligible h.left hb
  let i := (⟨_,hi⟩ : {i // Path.Basis.Eligible Q.η Q.η B₁ 4 (1/2) i})
  unfold matrixEvent Likelihood.mixed Path.Basis.walkSuccess at hm
  simp only [Set.mem_ofPred_eq,Path.mixedEvent] at hm
  have hs := hm.symm i
  have ht := hm.trace i
  have hu := hm.moments i
  have he := hm.openForm i
  have hd : min (1/2:ℝ) (4/2) = 1/2 := by norm_num
  simp only [i,Path.graphMatrices,h.same] at hs ht hu he
  change (graphMat P B₂ g u).IsSymm at hs
  change (graphMat P B₂ g u ^ 2).trace = (n:ℝ) at ht
  rw [hd] at hu he
  change WeightOK (operator (graphMat P B₂ g u)) ∧ _ ∧ _
  refine ⟨⟨symm_operator hs,(trace_operator_pow _ _).trans ht⟩,?_,?_⟩
  · simp only [graphH,Option.elim,trace_operator_pow,norm_operator]
    have hh := norm_operator (graphMat P B₂ g u) (graphX x z) 1
    rw [pow_one,pow_one] at hh
    rw [hh,graphX_eq]
    exact hu
  · simp only [graphH,Option.elim,form_operator,graphX_eq,← profile_dot h,← h.matched]
    simpa only [profileVector,graphMat,h.same,level] using he

theorem graph_kept (h : (network P hU H p).a o v ≠ 0) :
    (o,v) ∈ graphEvent U H p := by
  by_contra hh
  exact h (by simp [network,graphWeight,hh])

theorem graph_dir {h : Range P δ T} (hu : Guarantee h A U ε C p)
    (hd : C/√n ≤ 1/2) (hv : (o,v) ∈ graphEvent U (radius ε) p) : v.1 ≠ 0 := by
  rcases o with _|⟨g,u⟩
  · exact False.elim hv
  · exact (radial_bounds (hu.norm (v.1,(v.2.1,g,u),v.2.2) hv) hd).2.2

theorem graph_draw (h : Partners P Q δ T) (hp : P.B ≤ B₁)
    (hv : Guarantee h.right (matrixEvent Q n B₁ B₂ D c) V ε C p)
    (hn : 0 < n) (hl : 1/2 ≤ level P) (hd : C/√n ≤ 1/2)
    (hb : 4 ≤ b) (hb' : 8*profileBound δ T ≤ b) (hm : 2 + Path.momentCap D (1/2) ≤ b)
    (hr : (o,v) ∈ graphEvent V (radius ε) p) :
    Regular b (graphH P B₂ o) (graphSpike Q v) ∧
      |(graphSpike Q v).rate (graphH P B₂ o) - √(level P)*(1-gap P Q^2/2)| ≤ graphError D c C n := by
  rcases o with _|⟨g,u⟩
  · exact False.elim hr
  have hu : ((v.2.1,g,u),v.2.2) ∈ V := hr.2
  have hw := hv.norm (v.1,(v.2.1,g,u),v.2.2) hr
  have hx := graphX_norm hn v.2.1 (hv.restricted.good _ hu).1
  obtain ⟨hh,hs,he⟩ := graph_mixed h hp (hv.subset hu)
  have hq : 1/2 ≤ level Q := h.matched.symm ▸ hl
  have hν : Q.ν ≤ 2 := by nlinarith [h.right.strength_sq]
  refine ⟨radial_regular hh hw hd (graph_amp h.right hq hb hb') (amp_upper hb hν) ?_,
    radial_rate Q.strength.le hw hd (graph_target h) he⟩
  linarith only [hx,hs,hm]

theorem graph_forms (h : Partners P Q δ T) (hp : P.B ≤ B₁)
    (hu : Guarantee h.left (matrixEvent P n B₁ B₂ D c) U ε C p)
    (hv : Guarantee h.right (matrixEvent Q n B₁ B₂ D c) V ε C p)
    (hn : 0 < n) (hl : 1/2 ≤ level P) (hd : C/√n ≤ 1/2)
    (hb : 4 ≤ b) (hb' : 8*profileBound δ T ≤ b) (hm : 2 + Path.momentCap D (1/2) ≤ b) :
    Forms (network P hu.restricted.measurable (radius ε) p)
      (network Q hv.restricted.measurable (radius ε) p) (graphH P B₂) (graphSpike Q)
      b (level P) (gap P Q) (graphError D c C n) := by
  refine ⟨h.left.level_pos.le,by rw [profile_gap h]; positivity,?_,?_,fun _ => rfl,?_,?_⟩
  · exact fun _ _ hx => graph_dir hu hd (graph_kept hx)
  · exact fun u => (spike_feature Q.ν (signed u.2.1 u.2.2) u.1).symm
  · exact fun _ _ hx => (graph_draw h hp hv hn hl hd hb hb' hm (graph_kept hx)).1
  · exact fun _ _ hx => (graph_draw h hp hv hn hl hd hb hb' hm (graph_kept hx)).2


end GraphClustering.Replicate
end
