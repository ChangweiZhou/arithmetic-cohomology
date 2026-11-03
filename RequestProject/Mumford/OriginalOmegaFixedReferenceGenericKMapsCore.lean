module

public import RequestProject.Mumford.IntegralGenericKBaseChangeCore
public import RequestProject.Mumford.OriginalOmegaFixedReferenceLocalLatticeCore

/-! Direct K-generic comparisons and the exact original quotient references.
The maps extend the accepted actual integral H0 equivalences. Coefficient-one
and native field-change identities are separate receiver obligations. Reference bases are pulled back
with their original index; no new basis choice or comparison scalar is supplied.
Verification status is recorded separately. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] originalNativeH0GenericPrime originalNativeH0GenericCoeffAlgebra

local notation "Rv" => originalBaseAtPrime C E a v
local notation "Fv" => FractionRing (originalBaseAtPrime C E a v)

local instance originalFixedReferenceGenericKSourceAlgebra :
    Algebra (Localization.AtPrime v.asIdeal) (FractionRing (Localization.AtPrime v.asIdeal)) :=
  originalNativeFieldSourceAlgebra v

local instance originalFixedReferenceGenericKAlgebra :
    Algebra (Localization.AtPrime v.asIdeal) K :=
  originalHeightOneNumberFieldAlgebra v
local instance originalFixedReferenceGenericKTower :
    IsScalarTower (𝓞 K) (Localization.AtPrime v.asIdeal) K :=
  originalHeightOneNumberFieldAlgebra_tower v

/-- The actual P integral comparison extended directly to the original field K. -/
noncomputable def originalOmegaReferenceGenericKMap :
    (K ⊗[Rv] originalPOverLocalB C E a v) ≃ₗ[K]
      (K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) :=
  integralGenericKEquiv
    (R := 𝓞 K) (S := Rv) (K := K)
    (M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
    (N := originalPOverLocalB C E a v)
    (originalOmegaH0ToLocalAlgebraSections C E a v)

/-- The actual T integral comparison extended to the same original field. -/
noncomputable def originalOmegaSquaredReferenceGenericKMap :
    (K ⊗[Rv] originalTOverLocalB C E a v) ≃ₗ[K]
      (K ⊗[𝓞 K] HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) :=
  integralGenericKEquiv
    (R := 𝓞 K) (S := Rv) (K := K)
    (M := HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
    (N := originalTOverLocalB C E a v)
    (originalOmegaSquaredH0ToLocalAlgebraSections C E a v)

/-- Pull back the original quotient reference basis without changing its index
or its original canBasis/reindex recipe. -/
noncomputable def originalOmegaReferenceGenericKBasis :=
  (originalQuotientH0Data C E (omegaLine C).sheaf (omegaLine C).rankOne).basis.map
    (originalOmegaReferenceGenericKMap C E a v).symm

/-- The exact original squared quotient reference, with unchanged basis index. -/
noncomputable def originalOmegaSquaredReferenceGenericKBasis :=
  (originalQuotientH0Data C E (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)).basis.map
    (originalOmegaSquaredReferenceGenericKMap C E a v).symm

end ArithCoh.Mumford.OriginalS6Divisor
