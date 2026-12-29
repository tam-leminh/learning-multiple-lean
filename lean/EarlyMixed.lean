module

public import EarlyPrecision
public import EarlyMesh
public import FewMatrices

/-! The mixed trace under the true gate estimates the overlap with another profile. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory ProbabilityTheory GraphClustering.Replicate GraphClustering.Interval GraphClustering.Few GraphClustering.Inference GraphClustering.SearchLimit GraphClustering.Cube GraphClustering.Degree GraphClustering.LocalLaw
open scoped Topology NNReal ENNReal ContDiff RealInnerProductSpace Classical
namespace GraphClustering.Early

variable {ℓ : ℕ} {i j : Fin ℓ} {g : Given} {P : Population ℓ} {U : Set (Coords ℓ)}
variable {z x y : Point i j g} {r K a u δ T δ₀ B₀ B₁ B₂ l D c ξ b η α L : ℝ}
variable {h : Region P a u U z r K} {m n p k : ℕ} {levels : ℕ → ℝ}
variable [NeZero ℓ] {Q : Population ℓ} {o : Likelihood.Visible n ℓ} {v : Hidden n p ℓ}
variable {V : Set (PairTest.Vertex n ℓ)} {M ε C : ℝ}


theorem mixed_trace (e : Reference.Partners P Q δ T) (hp : P.B ≤ B₁) (hq : Q.B ≤ B₁)
    (hv : Likelihood.Guarantee e.right (matrixEvent Q n B₁ B₂ D c) V ε M p)
    (hr : (o,v) ∈ graphEvent V (Likelihood.radius ε) p) :
    |Path.innerTrace (entries (graphH P B₂ o)) (entries (graphH Q B₂ o)) -
      (1-Reference.gap P Q^2/2)| ≤ traceLoss c n := by
  rcases o with _|⟨G,w⟩
  · exact False.elim hr
  have hV : ((v.2.1,G,w),v.2.2) ∈ V := hr.2
  have hm := hv.subset hV
  have hi : Path.Basis.Eligible Q.η Q.η B₁ 4 (1/2) (Path.fromTriple P.η P.triple) := by
    rw [e.same]
    exact graph_eligible e.left hp
  let i := (⟨_,hi⟩ : {i // Path.Basis.Eligible Q.η Q.η B₁ 4 (1/2) i})
  let j := (⟨_,graph_eligible e.right hq⟩ : {i // Path.Basis.Eligible Q.η Q.η B₁ 4 (1/2) i})
  unfold matrixEvent Likelihood.mixed Path.Basis.walkSuccess at hm
  simp only [Set.mem_ofPred_eq,Path.mixedEvent] at hm
  have ht := hm.mixed i j
  rw [show min (1/2:ℝ) (4/2) = 1/2 by norm_num] at ht
  simp only [graphH,Option.elim,entries_operator,← profile_dot e]
  rw [real_inner_comm]
  simpa only [i,j,Path.graphMatrices,graphMat,e.same,profileVector,traceLoss] using ht

structure Grids (P : Population ℓ) (z : Point i j g) (r B : ℝ)
    (L : ℕ → Finset (Point i j g)) : Prop where
  count : ∀ k, ((L k).card : ℝ) ≤ B * exp (dimension ℓ g * s k)
  near : ∀ x ∈ Cube.cube z r, ∀ k, ∃ y ∈ L k, y ∈ Cube.cube z r ∧ cubeGap P y x ≤ spacing k

theorem grids (hij : i < j) (e : Limits h δ T δ₀ B₀ B₁ B₂) :
    ∃ B : ℝ, 0 ≤ B ∧ ∃ L, Grids P z r B L := by
  obtain ⟨F,_,hf⟩ := cube_close e
  obtain ⟨q,hq⟩ := pow_unbounded_of_one_lt F (by norm_num : (1:ℝ) < 2)
  refine ⟨(2:ℝ)^dimension ℓ g * exp (dimension ℓ g * s q),by positivity,
    fun k => mesh z r (q+k),?_,?_⟩
  · intro k
    refine (mesh_count hij z r (q+k)).trans_eq ?_
    rw [mul_assoc,← exp_add]
    unfold s
    rw [Nat.cast_add,add_mul,mul_add]
  · intro x hx k
    obtain ⟨y,hy,hx'⟩ := hf x hx (q+k)
    refine ⟨y,hy,mesh_subset z h.radius _ _ hy,hx'.trans ?_⟩
    unfold spacing
    rw [pow_add,mul_inv,← mul_assoc]
    apply mul_le_of_le_one_left (by positivity)
    rw [← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hq.le

theorem choose_near (e : Limits h δ T δ₀ B₀ B₁ B₂)
    {B : ℝ} {L : ℕ → Finset (Point i j g)} (hs : Grids P z r B L)
    (hx : x ∈ Cube.cube z r) (hn : 0 < n) (hl : 1/2 ≤ l) (hu : l ≤ 1)
    (hv : Likelihood.Guarantee (e.range hl (hu.trans (by norm_num)) x)
      (matrixEvent (h.pop l x) n B₁ B₂ D c) (graphSet (h.pop l x) n δ T B₁ B₂ D c ε) ε M p)
    (hp : Precise n D c M l C) (m : ℕ) (b : ℝ) :
    Selected (graph h l n p δ T B₁ B₂ D c ε x) (fun y => graphH (h.pop l y) B₂)
      L m (graphBound b δ T D) C l := by
  intro v hv'
  choose y hy using hs.near x hx
  let w : Fin m → Probe.Spike n p := fun i => graphSpike (h.pop l x) (v i).2
  have hu' : l ≤ 2 := by linarith
  have hw := graph_weights e hl hu' hx b D c ε n p
  refine ⟨y,w,fun i => hw (v i) (hv' i (Set.mem_univ _)),?_,?_⟩
  · funext i
    exact (spike_feature (h.pop l x).ν (Likelihood.signed (v i).2.2.1 (v i).2.2.2) (v i).2.1).symm
  intro k hk
  refine ⟨(hy k).1,?_⟩
  intro a
  have he := e.pair hl hu' (hy k).2.1 hx
  have hl' := h.signal (by linarith : 0 < l) (y k)
  have ha : (h.pop l (y k)).B ≤ B₁ := (e.graph _ _).trans e.mid.le
  have hb : (h.pop l x).B ≤ B₁ := (e.graph _ _).trans e.mid.le
  have hr : ((v a).1,(v a).2) ∈ graphEvent (graphSet (h.pop l x) n δ T B₁ B₂ D c ε)
      (Likelihood.radius ε) p := hv' a (Set.mem_univ _)
  obtain ⟨hg,_,hg',hg''⟩ := graph_limits b δ T D
  obtain ⟨hreg,hrate⟩ := graph_draw he ha hv hn (hl.trans_eq hl'.symm)
    hp.radial hg hg' hg'' hr
  have ht := mixed_trace he ha hb hv hr
  have hd : |Reference.gap (h.pop l (y k)) (h.pop l x)| ≤ spacing k := by
    rw [abs_of_nonneg (by rw [profile_gap he]; exact norm_nonneg _),h.profile (hy k).2.1 hx]
    exact (hy k).2.2
  rw [hl'] at hrate
  exact ⟨hreg,accuracy hp hu (mem_Icc.mp hk).2 hd hrate ht⟩

end GraphClustering.Early
end
