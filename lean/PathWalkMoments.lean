module
public import PathWalkLoss
public import PathWalkLead
public import PathWalkMeans

/-! Appendix N. Uniform comparison-law means and deletion moments for all candidate functions and all conditional loading laws on [0,2]. -/

@[expose] public section
noncomputable section
namespace GraphClustering.Path.Walk
open Degree GraphClustering.Path.Basis Finset MeasureTheory Filter
open scoped Classical


open scoped RealInnerProductSpace

variable {ℓ n L : ℕ} {δ R B ρ τ C G D : ℝ} {η : Param ℓ}
  {Q : Fin ℓ → Measure ℝ}

private theorem bounded_cut {t : ℝ} {e : Candidate}
    (h : Bounded t G e) (k : ℕ) : Bounded t G (truncate k e) := by
  have hG := (abs_nonneg _).trans (h.g 0)
  exact ⟨fun v => by simp only [truncate]; split; exact h.g v; simpa using hG,
    fun v => by simp only [truncate]; split; exact h.h v; simpa using hG, h.t⟩

theorem mean_bounds (hn : 0 < n) (hD : 0 ≤ D)
    (h : MeansAt η τ B G Q n L D)
    (ho : ∀ e, Bounded (Pattern.interactionCap η B) G e →
        |(∫ v, leadingOpen η (truncate (degreeCutoff n) e) L v ∂comparison n η τ Q) -
          ⟪vector η (fromTriple η (loadingTriple Q τ)), vector η e⟫| ≤ C * scale n)
    (ht : ∀ e f, Bounded (Pattern.interactionCap η B) G e →
        Bounded (Pattern.interactionCap η B) G f →
        |(∫ v, leadingTrace η (truncate (degreeCutoff n) e) (truncate (degreeCutoff n) f) L v
          ∂comparison n η τ Q) - ⟪vector η e, vector η f⟫| ≤ C * scale n)
    {ι : Type*} (e : ι → Candidate)
    (he : ∀ i, Bounded (Pattern.interactionCap η B) G (e i)) :
    MeanBounds n η τ Q L (fromTriple η (loadingTriple Q τ)) e D (D+C) := by
  have hr : (n:ℝ)⁻¹ ≤ scale n := by
    rw [← Real.rpow_neg_one, scale]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num)
  have hd := mul_le_mul_of_nonneg_left hr hD
  have hb (o : Bool) (j : ℕ) (hj : j+1 ∈ ({1,2,4} : Finset ℕ)) (i : ι) :
      center n η τ Q L o (fun _ : Fin (j+1) => e i) ≤ D :=
    (le_abs_self _).trans (h.bound o hj (fun _ => truncate (degreeCutoff n) (e i))
      (fun _ => bounded_cut (he i) _))
  refine ⟨?_,?_,hb true 1 (by decide),hb true 3 (by decide),hb false 3 (by decide)⟩
  · intro i
    unfold center
    rw [h.open_eq,add_mul]
    exact (ho _ (he i)).trans (le_add_of_nonneg_left
      (mul_nonneg hD (by unfold scale; positivity)))
  · intro i k
    have heq : (fun j => truncate (degreeCutoff n) (![e i,e k] j)) =
        ![truncate (degreeCutoff n) (e i),truncate (degreeCutoff n) (e k)] := by
      funext j
      fin_cases j <;> rfl
    unfold center
    rw [heq,add_mul]
    have hh := h.trace_le _ _ (bounded_cut (he i) (degreeCutoff n))
      (bounded_cut (he k) (degreeCutoff n))
    rw [div_eq_mul_inv] at hh
    exact (abs_sub_le _ _ _).trans
      (add_le_add (hh.trans hd) (ht _ _ (he i) (he k)))

/-- The comparison estimate has no walk-count or moment hypotheses.
The bound on the change of one block holds at every requested even order. -/
theorem walk_moments (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R G : ℝ)
    (hB : 0 < B) (hB' : B < 1) (hρ : 0 < ρ) :
    WalkMoments ℓ δ R B G ρ := by
  intro b hb
  obtain ⟨D,hD,hm⟩ := three ℓ hδ R hB hB' hρ id
    (fun j => 2*(max 1 (max G (G^2)))^j) (fun _ h => h)
  obtain ⟨A,_,hl⟩ := three ℓ hδ R hB hB' hρ
    (fun j => 2*b*j) (fun _ => 4^(2*b)) (fun j hj => by positivity)
  obtain ⟨c,hc,ht⟩ := leading_bounds ℓ hδ R G hB hB'
  have hd := zero_le_one.trans hD
  refine ⟨D,D+c,lossConstant b A,hd,add_nonneg hd hc,zero_le_one.trans (le_max_left ..),?_⟩
  filter_upwards [hm,hl,ht,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (2*R^2/δ))]
    with n hmean hloss htree hn hn'
  intro θ τ hθ hτ hcg Q _ hQ L hL hcut hp
  have ht' := hτ.trans (sub_le_self 1 hρ.le)
  have hi : Integrated θ τ Q n := integrated hδ hθ ht' hn' hQ
  have m : MeansAt θ τ B G Q n L D :=
    means_at hδ hθ ht' hn' hQ hi (hmean θ τ hθ hτ hcg Q hQ L hp)
  obtain ⟨ho,hf⟩ := htree θ τ hθ ht' hcg Q hQ L hL hcut hp
  exact ⟨mean_bounds hn hd m ho hf,loss_all hδ hθ ht' hn' hB hb hi
    (hloss θ τ hθ hτ hcg Q hQ L hp)⟩

end GraphClustering.Path.Walk
end
