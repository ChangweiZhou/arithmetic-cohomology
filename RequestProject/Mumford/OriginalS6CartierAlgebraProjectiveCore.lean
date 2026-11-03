module

public import RequestProject.Mumford.OriginalS6CartierAlgebraCore
public import RequestProject.DRR.FiniteTorsionFreeProjectiveCore
public import Mathlib.RingTheory.RingHom.Flat

/-! The same original Cartier algebra is finite projective by its actual finite-flat
structural morphism. No ambient curve-H0 finiteness or chosen basis is assumed. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Mumford.OriginalS6Divisor
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
attribute [local instance] originalCartierAlgebraInstance

/-- Flatness belongs to the original structural algebra action. -/
theorem originalCartierAlgebra_flat : Module.Flat (𝓞 K) Γ(E.D, ⊤) := by
  change (baseHom (E.ι ≫ C.f)).Flat
  have hflat : RingHom.Flat ((E.ι ≫ C.f).appTop.hom) := by
    simpa [Scheme.Hom.appLE] using
      ((E.ι ≫ C.f).flat_appLE (isAffineOpen_top _) (isAffineOpen_top _) le_rfl)
  exact RingHom.Flat.comp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (CommRingCat.of (𝓞 K))).inv))
    hflat

/-- The actual finite-flat Cartier algebra is projective over the arithmetic base. -/
theorem originalCartierAlgebra_projective : Module.Projective (𝓞 K) Γ(E.D, ⊤) := by
  haveI := originalCartierAlgebra_finite C E
  haveI := originalCartierAlgebra_flat C E
  haveI : Module.FinitePresentation (𝓞 K) Γ(E.D, ⊤) :=
    Module.finitePresentation_of_finite (𝓞 K) Γ(E.D, ⊤)
  exact Module.Flat.projective_of_finitePresentation

end ArithCoh.Mumford.OriginalS6Divisor
