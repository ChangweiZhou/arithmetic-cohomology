module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Data.Real.Basic

/-!
# §3 Jacobians of degenerating curves — graph definitions (1 of 2)

Faltings, "Arakelov geometry on degenerating curves" (Crelle 771, 2021), §3.
Dual graph `Γ = (V, E)`, the complex `ℤE → ℤV`, `H₁`, inner products,
Čech differential. See `Jacobians_Defs2` for degeneration data.
Assembly: `RequestProject.Faltings.Degenerating.Jacobians`.
-/

/-- Dual graph `Γ = (V, E)` of the special fiber: vertices ↔ components,
    edges ↔ double points, with orientation. -/
public structure DualGraph where
  V : Type
  E : Type
  fintypeV : Fintype V
  fintypeE : Fintype E
  start : E → V
  finish : E → V

/-- `d : ℤE → ℤV`, `d(e) = start(e) − finish(e)`. -/
@[expose] public noncomputable def DualGraph.boundary (Γ : DualGraph) :
    (Γ.E →₀ ℤ) →ₗ[ℤ] (Γ.V →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun e =>
    Finsupp.single (Γ.start e) (1 : ℤ) - Finsupp.single (Γ.finish e) 1

/-- `X = H₁(Γ; ℤ) = ker d`. -/
public noncomputable def DualGraph.cycleSpace (Γ : DualGraph) : Submodule ℤ (Γ.E →₀ ℤ) :=
  LinearMap.ker Γ.boundary

/-- Vertex count. -/
@[expose] public def DualGraph.vertCard (Γ : DualGraph) : ℕ := @Fintype.card Γ.V Γ.fintypeV

/-- Edge count. -/
@[expose] public def DualGraph.edgeCard (Γ : DualGraph) : ℕ := @Fintype.card Γ.E Γ.fintypeE

/-- Sum of component genera. -/
@[expose] public def DualGraph.sumCompGenus (Γ : DualGraph) (g : Γ.V → ℕ) : ℕ :=
  haveI := Γ.fintypeV
  ∑ v : Γ.V, g v

/-- Inner product on `ℝE`: `⟨x, y⟩ = Σₑ xₑ yₑ`. -/
@[expose] public def DualGraph.inner (Γ : DualGraph) (x y : Γ.E →₀ ℝ) : ℝ :=
  haveI := Γ.fintypeE
  ∑ e : Γ.E, x e * y e

/-- Scaled inner product `⟨·,·⟩ₛ` (multiply `e`-th coordinate by `sₑ`). -/
@[expose] public def DualGraph.scaledInner (Γ : DualGraph) (s : Γ.E → ℝ) (x y : Γ.E →₀ ℝ) : ℝ :=
  haveI := Γ.fintypeE
  ∑ e : Γ.E, s e * (x e * y e)

/-- Čech differential `δ : Gₘ^V → Gₘ^E`, `δ(u)ₑ = u_{start e}/u_{finish e}`.
    Two gluings give isomorphic bundles iff they differ by `δ` of `Gₘ^V`. -/
@[expose] public def DualGraph.cechBoundary (Γ : DualGraph) (M : Type*) [CommGroup M] :
    (Γ.V → M) →* (Γ.E → M) where
  toFun u := fun e => u (Γ.start e) / u (Γ.finish e)
  map_one' := by
    ext e
    simp
  map_mul' := by
    intro a b
    ext e
    simp only [Pi.mul_apply, div_mul_div_comm]

/-- Pointwise formula for `δ`. -/
public theorem DualGraph.cechBoundary_apply (Γ : DualGraph) (M : Type*)
    [CommGroup M] (u : Γ.V → M) (e : Γ.E) :
    Γ.cechBoundary M u e = u (Γ.start e) / u (Γ.finish e) := rfl
