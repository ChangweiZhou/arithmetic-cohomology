module

public import RequestProject.Mumford.OriginalOmegaNativeGenericH0Core

/-! Exact target-module structures extracted from the accepted actual H0 maps.
Verification status is recorded by source-bound receipts. These definitions
choose no new scalar action and assert no lattice equality. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

/-- Recover the target module already carried by a linear equivalence.
Explicit application with `@` obtains all data from the map's checked type;
no replacement action or additional typeclass premise is introduced. -/
def linearEquivTargetModule
    {S V W : Type*} [Semiring S] [AddCommMonoid V] [AddCommMonoid W]
    [Module S V] [mW : Module S W] (_e : V ≃ₗ[S] W) : Module S W := mW

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] originalNativeH0GenericPrime originalNativeH0GenericCoeffAlgebra
  originalNativeH0GenericSourceAlgebra originalNativeH0GenericTargetAlgebra
  originalNativeH0GenericTargetTower

local notation "Rv" => originalBaseAtPrime C E a v
local notation "Fv" => FractionRing (originalBaseAtPrime C E a v)

/-- The target action already carried by the accepted P generic map. -/
noncomputable def originalOmegaNativeGenericTargetModule :
    Module Rv (K ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :=
  @linearEquivTargetModule _ _ _ _ _ _ _ _
    (originalOmegaLocalGenericToOriginalH0 C E a v)

/-- The target action already carried by the accepted T generic map. -/
noncomputable def originalOmegaSquaredNativeGenericTargetModule :
    Module Rv (K ⊗[𝓞 K]
      HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :=
  @linearEquivTargetModule _ _ _ _ _ _ _ _
    (originalOmegaSquaredLocalGenericToOriginalH0 C E a v)

end ArithCoh.Mumford.OriginalS6Divisor
