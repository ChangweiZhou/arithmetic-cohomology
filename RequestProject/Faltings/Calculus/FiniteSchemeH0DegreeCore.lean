module

public import RequestProject.Faltings.Calculus.FiniteSchemeLineSectionsDegreeCore
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldDerivedH0Sections

/-! The genuine derived H0 of a line on a finite scheme has the dimension of the
actual coordinate algebra, with the same literal structure-map scalar action.
No component H1 vanishing or Euler-characteristic identity is asserted. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.Calculus
variable {k : Type} [Field k] [Finite k] {Z : Scheme.{0}}

/-- The original derived H0 is linearly equivalent to the finite coordinate algebra. -/
noncomputable def finiteScheme_lineH0EquivRing
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g]
    (L : Z.Modules) (hL : LocallyRankOne L) :
    let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    HR rho L 0 ≃ₗ[k] Γ(Z, ⊤) := by
  let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
  letI : Module k Γ(L, ⊤) := Module.compHom _ rho
  exact (originalDerivedH0_sectionsLinearEquiv rho L).trans
    (finiteScheme_lineSectionsEquivRing g L hL)

/-- The geometric degree on the right is coordinate-algebra dimension, not an Euler difference. -/
theorem finiteScheme_lineH0_finrank_eq
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g]
    (L : Z.Modules) (hL : LocallyRankOne L) :
    let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    Module.finrank k (HR rho L 0) = Module.finrank k Γ(Z, ⊤) :=
  by
    let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    exact (finiteScheme_lineH0EquivRing g L hL).finrank_eq

end ArithCoh.Faltings.Calculus
