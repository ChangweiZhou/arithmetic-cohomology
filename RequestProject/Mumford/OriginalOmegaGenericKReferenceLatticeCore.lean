module

public import RequestProject.Mumford.OriginalOmegaFixedReferenceGenericKMapsCore
public import RequestProject.Mumford.IntegralGenericKFixedReferenceLatticeCore

/-! The original quotient determinant ideals in the direct K-generic reference
bases. Every basis keeps the original global datum's index and is pulled back
by the named actual integral H0 comparison. No coordinate scalar is introduced.
Conditional source candidate; verification is recorded separately. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

/-- Read the integral module argument from the source tensor carrier of the
already checked generic comparison. The returned structure is the input
instance itself; no scalar action or equality is constructed. -/
private def fixedReferenceMapIntegralModule
    {S K N V : Type*} [CommRing S] [Field K] [Algebra S K]
    [AddCommMonoid N] [mN : Module S N]
    [AddCommMonoid V] [Module K V]
    (_g : (K ⊗[S] N) ≃ₗ[K] V) : Module S N := mN

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] originalNativeH0GenericPrime originalNativeH0GenericCoeffAlgebra
local notation "Rv" => originalBaseAtPrime C E a v
-- Reuse the exact already-checked instance constants stored in both named maps.
attribute [local instance] originalFixedReferenceGenericKAlgebra
  originalFixedReferenceGenericKTower

/-- The exact original quotient ideal, after native localization. -/
theorem originalOmegaReferenceGenericKBasis_detIdeal :
    detIdeal (originalOmegaReferenceGenericKBasis C E a v)
        (canLattice Rv K (originalPOverLocalB C E a v)) =
      Submodule.span Rv (((omegaDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := by
  let d := originalQuotientH0Data C E (omegaLine C).sheaf (omegaLine C).rankOne
  let localModule := @fixedReferenceMapIntegralModule _ _ _ _ _ _ _ _ _ _ _
    (originalOmegaReferenceGenericKMap C E a v)
  calc
    detIdeal (originalOmegaReferenceGenericKBasis C E a v)
        (canLattice Rv K (originalPOverLocalB C E a v)) =
        Submodule.span Rv (detIdeal d.basis
          (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)) : Set K) := by
      unfold originalOmegaReferenceGenericKBasis originalOmegaReferenceGenericKMap
      exact @integralGenericKEquiv_fixedReference_detIdeal
        (𝓞 K) Rv K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaLine C).sheaf) 0)
        (originalPOverLocalB C E a v)
        inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance localModule
        (Fin d.rank) inferInstance inferInstance d.basis
        (originalOmegaH0ToLocalAlgebraSections C E a v)
    _ = Submodule.span Rv ((d.lattice : Submodule (𝓞 K) K) : Set K) :=
      congrArg (fun L : Submodule (𝓞 K) K => Submodule.span Rv (L : Set K))
        d.lattice_eq.symm
    _ = Submodule.span Rv (((omegaDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := rfl

/-- The exact original squared quotient ideal, after native localization. -/
theorem originalOmegaSquaredReferenceGenericKBasis_detIdeal :
    detIdeal (originalOmegaSquaredReferenceGenericKBasis C E a v)
        (canLattice Rv K (originalTOverLocalB C E a v)) =
      Submodule.span Rv (((omegaSquaredDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := by
  let d := originalQuotientH0Data C E (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
  let localModule := @fixedReferenceMapIntegralModule _ _ _ _ _ _ _ _ _ _ _
    (originalOmegaSquaredReferenceGenericKMap C E a v)
  calc
    detIdeal (originalOmegaSquaredReferenceGenericKBasis C E a v)
        (canLattice Rv K (originalTOverLocalB C E a v)) =
        Submodule.span Rv (detIdeal d.basis
          (canLattice (𝓞 K) K (HR (baseHom (E.ι ≫ C.f))
            ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)) : Set K) := by
      unfold originalOmegaSquaredReferenceGenericKBasis originalOmegaSquaredReferenceGenericKMap
      exact @integralGenericKEquiv_fixedReference_detIdeal
        (𝓞 K) Rv K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (omegaSquaredSheaf C)) 0)
        (originalTOverLocalB C E a v)
        inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance inferInstance
        inferInstance inferInstance inferInstance localModule
        (Fin d.rank) inferInstance inferInstance d.basis
        (originalOmegaSquaredH0ToLocalAlgebraSections C E a v)
    _ = Submodule.span Rv ((d.lattice : Submodule (𝓞 K) K) : Set K) :=
      congrArg (fun L : Submodule (𝓞 K) K => Submodule.span Rv (L : Set K))
        d.lattice_eq.symm
    _ = Submodule.span Rv (((omegaSquaredDivisorQuotient C E) : Submodule (𝓞 K) K) : Set K) := rfl

end ArithCoh.Mumford.OriginalS6Divisor
