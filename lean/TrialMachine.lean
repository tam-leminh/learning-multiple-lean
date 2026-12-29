module

public import TrialMachineBase
public import GraphSweepCost

/-! Joint polynomial operation bound for all input dimensions and a uniform bound on trial length. -/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace GraphClustering.TrialMachine

open Filter Degree Inference GraphSample TrialSearch CandidateNet TrialCost
variable {ℓ n p k P : ℕ} [NeZero ℓ] {B : ℝ} {F : Classes ℓ}
open GraphSweepCost (Poly rows const)


theorem poly_dot {f g h : ℕ → ℕ → ℕ} (hn : Poly f) (ha : Poly g) (hb : Poly h) :
    Poly (fun n p => dot (f n p) (g n p) (h n p)) :=
  hn.mul (((ha.add hb).add (const 1)).add (const 1))

theorem poly_norm {f g h : ℕ → ℕ → ℕ} (hn : Poly f) (ha : Poly g) (hb : Poly h) :
    Poly (fun n p => normCost (f n p) (g n p) (h n p)) := by
  have hc := (((poly_dot hn hb hb).add (const 1)).add hb).add (const 1)
  have hs := ((((poly_dot hn ha ha).add (const 1)).add (hn.mul hc)).add ha).add (const 1)
  exact ((((poly_dot hn hs hs).add (const 1)).add (const 1)).add hs).add (const 1)

theorem poly_clip : Poly (fun n _ => clipCost n) := by
  have hd := poly_dot rows (const 0) (const 0)
  have ha := ((const 0).add hd).add (const 1)
  have hw := poly_dot rows ha (const 0)
  have hu := ((((const 0).add (poly_dot rows ha hw)).add (const 1)).add (const 1)).add
    ((hw.add hw).add (const 1))
  have hf := ((const 0).add (hu.add (const 1))).add (const 1)
  exact (rows.mul ((rows.mul rows).mul hf)).add ((rows.mul rows).mul hd)

theorem poly_step : Poly stepCost := by
  have p := GraphSweepCost.cols
  have hc := (rows.mul (const 2)).add (const 1)
  have ha := poly_dot rows (((const 0).add (poly_dot p (const 0) (const 0))).add (const 1)) hc
  have ht := poly_norm rows (poly_dot rows (poly_dot rows ha (const 0)) hc) hc
  have hr := poly_norm p (poly_dot p
    (((const 0).add (poly_dot rows (const 0) (const 0))).add (const 1)) hc) hc
  exact ((rows.mul ha).add (rows.mul ht)).add (p.mul hr)

theorem poly_accept : Poly acceptCost := by
  have p := GraphSweepCost.cols
  have hc := (rows.mul (const 2)).add (const 1)
  have hh := poly_dot rows (const 0) (poly_dot rows (const 0) (const 0))
  have ht := rows.mul ((poly_dot rows (poly_dot rows hc (const 0)) hc).add (const 1))
  have hv := ((const 0).add ((hh.add ((ht.add (const 0)).add (const 1))).add (const 1))).add
    (const 1)
  have hs := rows.mul (((rows.mul poly_step).add hv).add (const 1))
  have hr := (rows.mul ((hs.add (const 1)).add (const 1))).add (const 1)
  exact (poly_clip.add (p.mul (poly_norm p (const 0) (const 1)))).add hr

theorem poly_count (ℓ : ℕ) : Poly (fun n _ => slotCount ℓ n) := by
  have h := (((const 2).mul rows).add (const 1)).pow ℓ
  exact (rows.add (const 1)).mul (((h.mul h).mul (const 2)).mul (rows.add (const 1)))

omit [NeZero ℓ] in
theorem poly_search (F : Classes ℓ) (P : ℕ) : Poly (fun n p => searchCost F n p P) := by
  have p := GraphSweepCost.cols
  have h := (const (BitPosterior.gridCoeff F)).mul (rows.pow (2*ℓ-1))
  have hk := h.mul ((h.mul (const 3)).add (const 2))
  have hr := GraphSweepCost.raw_poly F 1 P
  have hs : Poly (fun n _ => GraphPacket.scaleCost F 1 n P) :=
    (rows.mul ((rows.mul (((const 2).mul (hr.add (const 1))).add (const 1))).add
      (const 1))).add (const 1)
  have hn := (((hs.add (const 1)).add (const 1)).add hr).add (const 1)
  have hw := (((const (ℓ+(ℓ+1))).mul hk).add ((rows.mul rows).mul hn)).add
    ((rows.mul p).mul (const 3))
  have hd := poly_dot rows (const 0) (const 0)
  have hf := rows.mul ((poly_dot rows hd hd).add (const 1))
  have hg := (((hf.add (const 0)).add (const 1)).add poly_accept).add (const 1)
  have hz := ((((const 0).add hs).add (const 1)).add hg).add (const 1)
  have ht := hw.add ((hk.add hz).add (const 1))
  exact hk.add ((poly_count ℓ).mul ((ht.add hk).add (const 1)))

omit [NeZero ℓ] in
theorem polynomial (F : Classes ℓ) (P : ℕ) : Poly (fun n p => budget F n p P) := by
  have p := GraphSweepCost.cols
  have hb := ((const 1).mul (rows.pow 4)).add ((const 29).mul (rows.pow P))
  have hr := hb.add ((rows.mul p).add ((poly_count ℓ).mul p))
  have hd := rows.mul (((rows.mul rows).mul (const 2)).add (const 1))
  have hp := (const (preCost F)).mul ((rows.add (const 1)).pow (bound ℓ))
  exact (hr.add (hd.add hp)).add (((const 8).mul (poly_search F P)).add (const 1))

/-- For the fixed design, every sample and every seed is handled by the same
program. The bound charges the Bernoulli and scalar Gaussian draws, the graph
fit and the complete ordered trial search. Fixed real literals and the order
of the finite mesh depend on the design and the dimensions only. -/
theorem full (F : Classes ℓ) (B₁ K Λ : ℝ) (hB : 0 < B) (hB' : B < 1) (t : Params) (k : ℕ) :
    ∃ A d : ℕ, ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (r : ℝ), steps t n r ≤ n →
      ∃ c : Program ℓ n p k B, c.Safe F ∧ c.cost ≤ A*(n+p+1)^d ∧
        ∀ Y z, c.eval F Y z = estimator F B₁ B K Λ r t Y z := by
  obtain ⟨P,hp⟩ := Path.Color.bitProgram_bounds hB hB' k 1
  obtain ⟨A,d,hpoly⟩ := polynomial F P
  refine ⟨A,d,?_⟩
  filter_upwards [eventually_gt_atTop 0,hp] with n hn h
  have hsize := (h _ (Path.Basis.walkCutoff_spec n hB hB').2.2).1
  have hbit : Path.Color.BitProgram n (Path.Basis.walkCutoff n B) k P :=
    ⟨hsize,fun hW hz ht => Path.Color.fitsAll_bit_approximate hW hz ht⟩
  intro p r ht
  obtain ⟨c,hc,hbound,he⟩ := build F B₁ K Λ r t hn hbit ht p
  exact ⟨c,hc,hbound.trans (hpoly n p),he⟩

end GraphClustering.TrialMachine
end
