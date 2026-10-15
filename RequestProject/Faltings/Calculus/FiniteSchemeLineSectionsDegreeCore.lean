module

public import RequestProject.Faltings.Calculus.OriginalFiniteFieldSemilocalLineDegree
public import RequestProject.Faltings.Calculus.OriginalFiniteFieldActualAffineLineSections
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! The literal finite-scheme structure map supplies the scalar action and finite
coordinate algebra. The actual line-section module is invertible by the checked
affine frame theorem. All scalar instances in the conclusions are explicit. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace
open ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.Calculus
variable {k : Type} [Field k] {Z : Scheme.{0}}

/-- The coordinate algebra is finite for the actual structure-map action. -/
theorem finiteScheme_sections_moduleFinite
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g] :
    letI : Algebra k Γ(Z, ⊤) :=
      (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom).toAlgebra
    Module.Finite k Γ(Z, ⊤) := by
  let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
  have hg : g.appTop.hom.Finite :=
    ((HasAffineProperty.iff_of_isAffine (P := @IsFinite) (f := g)).mp inferInstance).2
  exact hg.comp (RingHom.Finite.of_surjective _
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective)

/-- A genuine line on the actual finite scheme has the same k-linear section
module as its coordinate algebra, with the structure-map scalar action. -/
noncomputable def finiteScheme_lineSectionsEquivRing [Finite k]
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g]
    (L : Z.Modules) (hL : LocallyRankOne L) :
    let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    letI : Module k Γ(L, ⊤) := Module.compHom _ rho
    Γ(L, ⊤) ≃ₗ[k] Γ(Z, ⊤) := by
  let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
  letI : Module k Γ(L, ⊤) := Module.compHom _ rho
  letI : IsScalarTower k Γ(Z, ⊤) Γ(L, ⊤) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r s
    rfl
  letI : IsAffine Z := isAffine_of_isAffineHom g
  letI : Module.Finite k Γ(Z, ⊤) := finiteScheme_sections_moduleFinite g
  letI : Module.Invertible Γ(Z, ⊤) Γ(L, ⊤) :=
    originalAffine_lineSheafSections_invertible L hL
  exact originalFiniteField_finiteAlgebraInvertibleLinearEquiv

/-- The independent coordinate-algebra dimension equals the actual line-section dimension. -/
theorem finiteScheme_lineSections_finrank_eq [Finite k]
    (g : Z ⟶ Spec (CommRingCat.of k)) [IsFinite g]
    (L : Z.Modules) (hL : LocallyRankOne L) :
    let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    letI : Module k Γ(L, ⊤) := Module.compHom _ rho
    Module.finrank k Γ(L, ⊤) = Module.finrank k Γ(Z, ⊤) :=
  by
    let rho := g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    letI : Algebra k Γ(Z, ⊤) := rho.toAlgebra
    letI : Module k Γ(L, ⊤) := Module.compHom _ rho
    exact (finiteScheme_lineSectionsEquivRing g L hL).finrank_eq

end ArithCoh.Faltings.Calculus
