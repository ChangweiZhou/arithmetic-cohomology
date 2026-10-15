module

public import RequestProject.Mumford.OriginalOmegaNativeGenericLatticeCore
public import RequestProject.Mumford.DeterminantIdealScalarSpanCore
public import RequestProject.Mumford.OriginalS6QuotientReferenceDataCore

/-! Actual localized original quotient determinant ideals in the unchanged
original global K-reference bases. Verification status is recorded by source-bound
receipts. These equalities use native R_v-span and original lattice_eq; no new
comparison scalar or global gluing statement is introduced. -/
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
  originalNativeH0GenericSourceAlgebra originalNativeH0GenericTargetAlgebra
  originalNativeH0GenericTargetTower

local notation "Rv" => originalBaseAtPrime C E a v
local notation "Fv" => FractionRing (originalBaseAtPrime C E a v)

/-- Exact native scalar extension of the original Omega quotient determinant
ideal, computed after the named actual generic H0 map in its original basis. -/
theorem originalOmegaLocalGeneric_fixedReference_detIdeal :
    letI : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
    letI : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v
    letI := originalOmegaNativeGenericTargetModule C E a v
    detIdeal (originalQuotientH0Data C E (omegaLine C).sheaf (omegaLine C).rankOne).basis
        ((canLattice Rv Fv (originalPOverLocalB C E a v)).map
          (originalOmegaLocalGenericToOriginalH0 C E a v).toLinearMap) =
      Submodule.span Rv (((omegaDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := by
  letI : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
  letI : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v
  letI := originalOmegaNativeGenericTargetModule C E a v
  let d := originalQuotientH0Data C E (omegaLine C).sheaf (omegaLine C).rankOne
  calc
    detIdeal d.basis
        ((canLattice Rv Fv (originalPOverLocalB C E a v)).map
          (originalOmegaLocalGenericToOriginalH0 C E a v).toLinearMap) =
        detIdeal d.basis (Submodule.span Rv
          (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0) : Set _)) :=
      congrArg (detIdeal d.basis) (originalOmegaLocalGenericToOriginalH0_canLattice C E a v)
    _ = Submodule.span Rv (detIdeal d.basis
          (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)) : Set K) :=
      detIdeal_scalarSpan d.basis _
    _ = Submodule.span Rv ((d.lattice : Submodule (𝓞 K) K) : Set K) :=
      congrArg (fun L : Submodule (𝓞 K) K => Submodule.span Rv (L : Set K))
        d.lattice_eq.symm
    _ = Submodule.span Rv (((omegaDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := rfl

/-- Exact native scalar extension of the original OmegaSquared quotient determinant
ideal, computed after the named actual generic H0 map in its original basis. -/
theorem originalOmegaSquaredLocalGeneric_fixedReference_detIdeal :
    letI : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
    letI : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v
    letI := originalOmegaSquaredNativeGenericTargetModule C E a v
    detIdeal (originalQuotientH0Data C E (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)).basis
        ((canLattice Rv Fv (originalTOverLocalB C E a v)).map
          (originalOmegaSquaredLocalGenericToOriginalH0 C E a v).toLinearMap) =
      Submodule.span Rv (((omegaSquaredDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := by
  letI : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
  letI : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v
  letI := originalOmegaSquaredNativeGenericTargetModule C E a v
  let d := originalQuotientH0Data C E (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
  calc
    detIdeal d.basis
        ((canLattice Rv Fv (originalTOverLocalB C E a v)).map
          (originalOmegaSquaredLocalGenericToOriginalH0 C E a v).toLinearMap) =
        detIdeal d.basis (Submodule.span Rv
          (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0) : Set _)) :=
      congrArg (detIdeal d.basis) (originalOmegaSquaredLocalGenericToOriginalH0_canLattice C E a v)
    _ = Submodule.span Rv (detIdeal d.basis
          (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)) : Set K) :=
      detIdeal_scalarSpan d.basis _
    _ = Submodule.span Rv ((d.lattice : Submodule (𝓞 K) K) : Set K) :=
      congrArg (fun L : Submodule (𝓞 K) K => Submodule.span Rv (L : Set K))
        d.lattice_eq.symm
    _ = Submodule.span Rv (((omegaSquaredDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := rfl

end ArithCoh.Mumford.OriginalS6Divisor
