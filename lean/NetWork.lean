module

public import NetWorkBound

/-! Lemma 21. A single finite program works for all fit, information and spacing inputs. -/

@[expose] public section
noncomputable section
open Finset Filter Real GraphClustering.Degree GraphClustering.Cube GraphClustering.NetEval
open scoped Topology Classical
namespace GraphClustering.CandidateNet.Work

variable {ℓ n : ℕ} {δ R τ₀ τ B : ℝ} {g : Given} {i : Index ℓ n}


def mesh (ℓ n : ℕ) := Uniform.Ordered.items (Index ℓ n)

theorem mesh_length (ℓ n : ℕ) : (mesh ℓ n).length = meshSize ℓ n := by
  rw [mesh,Uniform.Ordered.length,grid_size]
  rfl

/-- The order is fixed independently of the real inputs. The output follows
the chosen order through the list filter and the right-to-left greedy scan. -/
theorem compile_mesh (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (τ₀ : ℝ) (g : Given) (l : List (Index ℓ n)),
      l.Perm (mesh ℓ n) → ∃ c : Machine ℓ,
        Implements c δ R τ₀ τ B g l ∧
        ∀ x : Args ℓ, Domain δ R x → c.Safe x ∧
          c.work x ≤ coefficient ℓ * (n+1)^exponent ℓ ∧
          ((c.run x).map Prod.fst).Nodup ∧
          ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ c.run x ↔
            e ∈ thin (x.D*x.s) (keptAt l τ₀ τ B g x) ∧ v = covariance x.fit e := by
  filter_upwards [eventually_gt_atTop 0,certified ℓ hδ R hτ hB] with n hn hc
  intro τ₀ g l hl
  obtain ⟨c,h⟩ := machine_exists hn hδ hc τ₀ g l
    (hl.length_eq.trans (mesh_length ℓ n)).le
  exact ⟨c,h,fun x hx =>
    ⟨h.safe hx,h.sized.polynomial x,(h.outputs hx).1,h.mem_iff hx⟩⟩

/-- Polynomial operation bound for the exact list in NetGrid. The estimated
degree parameter is an input. Costs include the safe strength approximation,
all tests, thinning and writing all coordinates and covariance estimates. -/
theorem candidates_polynomial (ℓ : ℕ) [NeZero ℓ] (hδ : 0 < δ) (R : ℝ)
    (hτ : τ < 1) (hB : B < 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (τ₀ : ℝ) (g : Given), ∃ c : Machine ℓ,
      Implements c δ R τ₀ τ B g (mesh ℓ n) ∧
      ∀ (η : Param ℓ) (p : Info) (M D s : ℝ), InBox δ R η → 1 ≤ D → 0 < s →
        let x : Args ℓ := ⟨η,p,M,D,s⟩
        c.Safe x ∧ c.work x ≤ coefficient ℓ * (n+1)^max (2*ℓ+10) (4*ℓ+2) ∧
        ((c.run x).map Prod.fst).Nodup ∧
        ((c.run x).map Prod.fst).toFinset = candidates n η τ₀ τ B g p M D s ∧
        ∀ (e : Triple ℓ) (v : ℝ), (e,v) ∈ c.run x ↔
          e ∈ candidates n η τ₀ τ B g p M D s ∧ v = covariance η e := by
  filter_upwards [compile_mesh ℓ hδ R hτ hB] with n hn
  intro τ₀ g
  obtain ⟨c,h,_⟩ := hn τ₀ g (mesh ℓ n) (List.Perm.refl _)
  refine ⟨c,h,?_⟩
  intro η p M D s hη hD hs x
  have hx : Domain δ R x := ⟨hη,hs,hD⟩
  exact ⟨h.safe hx,h.sized.polynomial x,(h.outputs hx).1,(h.outputs hx).2.1,h.mem_iff hx⟩

end GraphClustering.CandidateNet.Work
end
