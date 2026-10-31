module

public import RequestProject.BaseLinear.FrameZeroCoordinatesCore
public import RequestProject.BaseLinear.SchemeCechComplexCore
public import RequestProject.BaseLinear.FiniteProjectiveModelExistenceCore
public import RequestProject.BaseLinear.FlatSectionRingCore

@[expose] public section
noncomputable section
universe u
open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace Limits
  ArithCoh.Geom ArithCoh.SheafCoh
namespace ArithCoh.Curves

section Dedekind

variable {X : Scheme.{u}} {R : Type u} [CommRing R] (φ : R →+* Γ(X, ⊤)) {L : X.Modules}
  {𝔘 : FiniteAffineCover X}

/-- `H⁰` of the `R`-linear Čech complex is `R`-torsion-free if the rings `Γ(Uᵢ, 𝒪_X)` are (the
local frames embed `H⁰` into `∏ Γ(Uᵢ, 𝒪_X)`, `R`-linearly). -/
theorem cechComplexR_H0_torsionFree (A : LineBundleAtlas L 𝔘)
    (htf : ∀ i, Module.IsTorsionFree R (ΓR φ (𝔘.U i))) :
    Module.IsTorsionFree R (TwoTermH0 (cechComplexR φ L 𝔘)) := by
  haveI := htf
  refine isTorsionFree_of_injective ((frameC0R φ A).toLinearMap ∘ₗ (LinearMap.ker _).subtype) ?_
  exact (frameC0R φ A).injective.comp Subtype.val_injective

/-- **Existence of finite projective geometric models** over a Dedekind domain `R`: given finite
`H⁰(X, L)`, `H¹(X, L)` over `R` (with their canonical `R`-module structures) and `R`-torsion-free
section rings on the cover. -/
theorem exists_projectiveGeomModel [IsDedekindDomain R] (A : LineBundleAtlas L 𝔘)
    (h0 : Module.Finite R (HR φ L 0)) (h1 : Module.Finite R (HR φ L 1))
    (htf : ∀ i, Module.IsTorsionFree R (ΓR φ (𝔘.U i))) :
    Nonempty (FiniteProjectiveModel R (cechComplexR φ L 𝔘)) :=
  exists_finiteProjectiveModel (Module.Finite.equiv (cechComplexR_H0_sheaf φ L 𝔘).symm)
    (cechComplexR_H0_torsionFree φ A htf) (Module.Finite.equiv (cechComplexR_H1_sheaf φ A).symm)

end Dedekind

end ArithCoh.Curves
