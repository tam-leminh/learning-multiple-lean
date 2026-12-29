module

public import MatrixSearchGeneralShell

/-! Conditional error of the finite search. The inputs allow an arbitrary observation
map and any conditional list obeying the geometric and cycle bounds. -/

@[expose] public section
noncomputable section
open Finset Filter Real MeasureTheory GraphClustering.Cycle GraphClustering.SearchLimit GraphClustering.Replicate
open scoped Classical ENNReal Topology
namespace GraphClustering.MatrixSearch.General

variable {I Ω : Type} {m n p d J : ℕ} {C K l ε α δ Q : ℝ} {levels : ℕ → ℝ}
structure Setup (I Ω : Type) (m n p : ℕ) where
  entries : ℕ → Finset I
  score : ℕ → I → Ω → ℝ
  report : ℕ → I → Ω → ℝ
  observe : ScaleData.Sample m n p → Ω
  dist : ℕ → I → ℝ
  overlap : ℕ → I → ℝ
  truth : ℝ
  G : Fin m → Path.Mat n
  A : ℕ → I → Fin m → ScaleData n p

def Setup.error (s : Setup I Ω m n p) (a : ℝ) : Set (ScaleData.Sample m n p) :=
  s.observe ⁻¹' {y |
    a < |answer m (searchHorizon n) s.entries s.score s.report y - s.truth|}

def Setup.shells (s : Setup I Ω m n p) :=
  General.shells s.entries (fun j g => shell j (s.dist j g))

def Setup.value (s : Setup I Ω m n p) (j : ℕ) (g : I) :=
  fun z => s.score j g (s.observe z)

structure Verified (s : Setup I Ω m n p) (d J : ℕ) (C K l ε : ℝ) : Prop where
  horizon : J ≤ searchHorizon n
  cover : ∀ j ∈ Icc 1 J, ∃ g ∈ s.entries j, s.dist j g ≤ C / (2:ℝ)^j
  count : ∀ j ∈ Icc 1 (searchHorizon n), ∀ R : ℝ, 1 / (2:ℝ)^j ≤ R →
    (((s.entries j).filter fun g => s.dist j g ≤ R).card : ℝ) ≤ C * (R / (1 / (2:ℝ)^j))^d
  aspect : Diag.Aspect (Fin n) (Fin p) K
  symm : ∀ i, (s.G i).IsSymm
  tr2 : ∀ i, (s.G i ^ 2).trace = (n:ℝ)
  tr4 : ∀ i, (s.G i ^ 4).trace ≤ K*n
  nonneg : 0 ≤ ε
  cutoff : ∀ j ∈ Icc 1 (searchHorizon n), (4:ℝ)^j * (ε + max (l-1) 0) ≤ 1
  near : ∀ j ∈ Icc 1 J, (4:ℝ)^j * (ε + |1-l|) ≤ 1
  geometry : ∀ j ∈ Icc 1 (searchHorizon n), ∀ g ∈ s.entries j,
    0 ≤ s.dist j g ∧ s.dist j g ≤ 2 ∧ 0 ≤ s.overlap j g ∧
    ε ≤ l * s.overlap j g ∧ s.overlap j g = 1 - (s.dist j g)^2 / 2
  conditional : ∀ j ∈ Icc 1 (searchHorizon n), ∀ g ∈ s.entries j,
    s.value j g = ScaleData.candidate (s.A j g) j ∧
    (∀ i, (s.A j g i).G = s.G i) ∧
    (∀ i, (s.A j g i).Accurate (s.overlap j g) l ε) ∧
    ∀ h ≤ j, ∀ i, Diag.Hyp (4^j) K (log n) (ScaleData.coordinates (4^h) (s.A j g) i)

variable {s : Setup I Ω m n p}
theorem Verified.comparison (v : Verified s d J C K l ε)
    {j h : ℕ} {g : I} {near : Bool} (hj : j ∈ Icc 1 (searchHorizon n))
    (hg : g ∈ s.entries j) (hh : h ≤ j) (hw : (2:ℝ)^h * s.dist j g ≤ C)
    (hs : h < j → 1/2 ≤ (2:ℝ)^h * s.dist j g) (hn : near → j ∈ Icc 1 J) :
    ScaleData.MatchHyp K (C^2/2) m n p j h (s.value j g) (SearchLimit.residual s.G h) near := by
  obtain ⟨hz, _, hu, hp, hd⟩ := v.geometry j hj g hg
  obtain ⟨ha, ht⟩ := shell_of_distance hh hz hu v.nonneg hp hd hw (v.cutoff j hj) hs
  obtain ⟨hv, hG, he, hH⟩ := v.conditional j hj g hg
  refine ⟨s.A j g, s.overlap j g, l, ε, hv, ?_, he, ha, ht,
    fun e => v.near j (hn e), v.aspect, hH h hh⟩
  funext z
  simp only [SearchLimit.residual, ScaleData.purePrefix, hG]

theorem Verified.count_shells (v : Verified s d J C K l ε)
    (j : ℕ) (hj : j ∈ Icc 1 (searchHorizon n)) (h : ℕ) (hh : h ∈ range (j+1)) :
    ((s.shells j h).card : ℝ) ≤ C * 2^d * exp (d * (shellScale j - shellScale h)) :=
  shell_count s.entries s.dist (Nat.le_of_lt_succ (mem_range.mp hh))
    (fun g hg => (v.geometry j hj g hg).2.1) (v.count j hj)

theorem Verified.all (v : Verified s d J C K l ε) (hC : 2 ≤ C)
    (j : ℕ) (hj : j ∈ Icc 1 (searchHorizon n)) (h : ℕ) (_ : h ∈ range (j+1))
    (g : I) (hg : g ∈ s.shells j h) :
    ScaleData.MatchHyp K (C^2/2) m n p j h (s.value j g) (SearchLimit.residual s.G h) false := by
  obtain ⟨hm, hh⟩ := mem_filter.mp hg
  change shell j (s.dist j g) = h at hh
  subst h
  exact v.comparison hj hm (shell_le _ _) ((shell_width j (v.geometry j hj g hm).2.1).trans hC)
    shell_separated (by simp)

theorem Verified.best (v : Verified s d J C K l ε) (fallback : I) :
    ∃ best : ℕ → I, (∀ j ∈ Icc 1 J, best j ∈ s.entries j) ∧
      ∀ j ∈ Icc 1 J, ScaleData.MatchHyp K (C^2/2) m n p j j
        (s.value j (best j)) (SearchLimit.residual s.G j) true := by
  obtain ⟨best, hb⟩ := cover_choice s.entries s.dist fallback v.cover
  refine ⟨best, fun j hj => (hb j hj).1, fun j hj => ?_⟩
  have hm : j ∈ Icc 1 (searchHorizon n) :=
    mem_Icc.mpr ⟨(mem_Icc.mp hj).1, (mem_Icc.mp hj).2.trans v.horizon⟩
  exact v.comparison hm (hb j hj).1 le_rfl (hb j hj).2 (by simp) (fun _ => hj)

/-- A target error above the displayed tolerance forces the winning entry into
an early shell. This formulation also allows a small data-dependent fit error. -/
def Setup.detects (s : Setup I Ω m n p) (Q α t : ℝ) : Prop :=
  ∀ z, ∀ j ∈ Icc 1 (searchHorizon n), ∀ g ∈ s.entries j,
    exp (-α*t) < |s.report j g (s.observe z) - s.truth| →
    exp (-α*t) < Q * s.dist j g

theorem Verified.early (v : Verified s d J C K l ε) {t : ℝ}
    (hQ : 0 < Q) (hd : s.detects Q α t) {best : ℕ → I}
    (hb : ∀ j ∈ Icc 1 J, best j ∈ s.entries j) :
    s.error (exp (-α*t)) ⊆
      earlyWinner m (upperSplit α (log (2*Q)) t) J (searchHorizon n)
        s.shells s.value (fun j => s.value j (best j)) := by
  refine bad_subset_early s.observe s.score s.report s.entries
    (fun j g => shell j (s.dist j g)) best s.truth _ v.horizon hb
    (fun _ _ _ _ => shell_le _ _) ?_
  exact fun z j hj g hg he =>
    shell_early j (v.geometry j hj g hg).2.1 hQ (hd z j hj g hg he)

theorem search_bound (hm : 0 < m) (hd : m = 2*d)
    (ht : Tendsto levels atTop (𝓝 1)) (hK : 1 ≤ K) (hC : 2 ≤ C) (hQ : 0 < Q)
    (hα : 0 < α) (hα' : α < 1) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ {p : ℕ} [NeZero p] {I Ω : Type} (s : Setup I Ω m n p)
      (_ : I) {l ε : ℝ}, Verified s d (last (levels n) n) C K l ε →
      s.detects Q α (clock (levels n) n) →
      (ScaleData.law m n p).real (s.error (exp (-α * clock (levels n) n))) <
        (2 / π) * arcsin √α + δ := by
  have hC' : 0 < C := by linarith
  have he := early_winner_bound hm hd ht hK (by positivity : 0 ≤ C^2/2)
    (by positivity : 0 ≤ C * 2^d) hα hα' (log (2*Q)) hδ
  filter_upwards [he] with n hn
  intro p _ I Ω s fallback l ε v hv
  obtain ⟨best, hbest, hmatch⟩ := v.best fallback
  have h := hn s.shells s.value (fun j => s.value j (best j)) s.G v.aspect v.symm v.tr2 v.tr4
    v.count_shells (v.all hC) hmatch
  let _ : IsProbabilityMeasure (ScaleData.law m n p) := Coupling.blocks_prob (Fin m) n (Fin p)
  exact (measureReal_mono (v.early hQ hv hbest)).trans_lt h

end GraphClustering.MatrixSearch.General
end
