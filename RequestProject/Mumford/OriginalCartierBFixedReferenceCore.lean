module

public import RequestProject.Mumford.OriginalOmegaFixedReferenceLocalLatticeCore
public import RequestProject.SerreLambda.IntegralDeterminantDataConstructorCore

/-! The original finite-Cartier-algebra denominator reference and its exact
native localized determinant lattice. The global datum is the unchanged
original canBasis/reindex recipe. Verification status is recorded separately. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration
open ArithCoh.DRR.MumfordCanonicalDivisor
open scoped TensorProduct
attribute [local instance] RestrictScalars.moduleOrig
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

local instance originalCartierBReferenceCoeffAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

/-- Exact original declaration from OriginalS6HeightOneNormReferenceScalars.
Its generic reference basis is the retained canBasis/reindex recipe. -/
noncomputable def originalCartierBGlobalDetData :
    IntegralDeterminantData (𝓞 K) K Γ(E.D, ⊤) := by
  haveI : Module.Finite (𝓞 K) Γ(E.D, ⊤) :=
    originalCartierAlgebra_finite C E
  exact integralDeterminantData (𝓞 K) K Γ(E.D, ⊤)

variable (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] originalNativeH0GenericPrime originalNativeH0GenericSourceAlgebra
local notation "Rv" => originalBaseAtPrime C E a v
local notation "Fv" => FractionRing (originalBaseAtPrime C E a v)

/-- The original B denominator reference is preserved under the named actual
generic comparison, with exactly the native local coefficient action. -/
theorem originalBLocalGeneric_fixedReference_detIdeal :
    letI : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
    letI : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v
    detIdeal (originalCartierBGlobalDetData C E).basis
        ((canLattice Rv Fv (originalBAtPrime C E a v)).map
          (originalBLocalGenericToOriginalSections C E a v).toLinearMap) =
      Submodule.span Rv
        (((originalCartierBGlobalDetData C E).lattice : Submodule (𝓞 K) K) : Set K) := by
  letI : Algebra Rv K := originalHeightOneNumberFieldAlgebra v
  letI : IsScalarTower (𝓞 K) Rv K := originalHeightOneNumberFieldAlgebra_tower v
  let d := originalCartierBGlobalDetData C E
  calc
    detIdeal d.basis
        ((canLattice Rv Fv (originalBAtPrime C E a v)).map
          (originalBLocalGenericToOriginalSections C E a v).toLinearMap) =
        detIdeal d.basis (Submodule.span Rv
          (canLattice (𝓞 K) K Γ(E.D, ⊤) : Set (K ⊗[𝓞 K] Γ(E.D, ⊤)))) :=
      congrArg (detIdeal d.basis) (originalBLocalGenericToOriginalSections_canLattice C E a v)
    _ = Submodule.span Rv (detIdeal d.basis
          (canLattice (𝓞 K) K Γ(E.D, ⊤)) : Set K) :=
      detIdeal_scalarSpan d.basis _
    _ = Submodule.span Rv ((d.lattice : Submodule (𝓞 K) K) : Set K) :=
      congrArg (fun L : Submodule (𝓞 K) K => Submodule.span Rv (L : Set K))
        d.lattice_eq.symm

end ArithCoh.Mumford.OriginalS6Divisor
