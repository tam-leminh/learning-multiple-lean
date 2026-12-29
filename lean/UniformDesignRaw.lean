module

public import UniformDesign

/-! The stored path calculation with only the scalar design, the graph,
the two bit arrays and the candidate supplied by the search. Equality
of complete steps includes costs, writes and domain conditions. -/

set_option autoImplicit false
set_option warningAsError true

@[expose] public section
noncomputable section
namespace GraphClustering.UniformDesign

open Inference Degree GraphSample UniformDyadic UniformRaw.Cache
variable {ℓ n L R : ℕ}

def posterior (w : Constants) (P : Pass ℓ n) (g : Graph n) (z : BitPosterior.Words n) :
    Step (Registers ℓ n) :=
  let x := input w g
  next (charge (n * UniformBits.width (n^3))) fun _ =>
  next (buffer fun j : Fin (2*ℓ) => scalar x (P.freq j)) fun freq =>
  let y := NetFit.read (ℓ := ℓ) (w.lo,w.hi,freq)
  next (buffer fun i : Fin ℓ => scalar y (P.fit.weight i)) fun w =>
  next (buffer fun i : Fin ℓ => scalar y (P.fit.rate i)) fun r =>
  next (buffer fun v : Fin n => buffer fun i : Fin ℓ => scalar x (P.prob v i)) fun q =>
  next (buffer fun v : Fin n => buffer fun i : Fin ℓ => scalar x (P.path v i)) fun h =>
  next (buffer fun v : Fin n => binary (fun j => Path.Color.bit (z v j)) P.seed) fun u =>
  next (buffer fun v : Fin n => buffer fun i : Fin ℓ =>
    scalar (selectInput (q v) (u v)) (P.pick i)) fun hot =>
  next (buffer fun v : Fin n => scalar (auxInput (w,r) (hot v)) P.aux) fun aux =>
  done ((w,r),fun v s => match s with
    | .probability i => q v i
    | .endpoint i => h v i
    | .selected i => hot v i
    | .propensity => aux v)

variable (g : Graph n) (z : BitPosterior.Words n) (e : Triple ℓ)

theorem posterior_eq (F : Classes ℓ) (P : Pass ℓ n) :
    posterior (constants F) P g z = UniformRaw.Cache.posterior P F g z := by
  unfold posterior
  rw [input_eq]
  rfl

def setup (w : Constants) (S : UniformRaw.Stage ℓ n) : Step (Inputs n) :=
  next (posterior w S.pass g z) fun t =>
  next (scalar (auxInput t.1 0) S.mean) fun μ =>
  next (buffer fun v : Fin n => buffer fun w : Fin n =>
    scalar ![Path.bit (g (v,w)), Path.bit (g (w,v)), μ,
      t.2 v .propensity, t.2 w .propensity] S.entry) fun W =>
  let endpoint := fun (u : Fin ℓ → ℝ) => buffer fun v : Fin n =>
    scalar (Sum.elim (fun i => t.2 v (.endpoint i)) u) S.weight
  next (endpoint e.1) fun G =>
  next (endpoint e.2.1) fun H =>
  done ⟨Matrix.of W,G,H⟩

theorem setup_eq (F : Classes ℓ) (S : UniformRaw.Stage ℓ n) :
    setup g z e (constants F) S = UniformRaw.Cache.setup S F g z e := by
  unfold setup
  rw [posterior_eq]
  rfl

def execute (w : Constants) (a : UniformRaw.Program ℓ n L R)
    (b : Path.Color.Bits n L R n) : Step (UniformRaw.Output n) :=
  next (setup g z e w a.setup) fun x =>
  next (colors a.colors b) fun h =>
  next (recurrence a.dp x.center h e.2.2) fun A =>
  next (merge a.setup x A) fun M =>
  finish a.finish M

theorem execute_eq (F : Classes ℓ) (a : UniformRaw.Program ℓ n L R)
    (b : Path.Color.Bits n L R n) :
    execute g z e (constants F) a b = UniformRaw.Cache.execute a F g z b e := by
  unfold execute
  rw [setup_eq]
  rfl

end GraphClustering.UniformDesign
end
