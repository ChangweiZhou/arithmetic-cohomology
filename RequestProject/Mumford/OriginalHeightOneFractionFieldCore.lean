module

public import RequestProject.Mumford.OriginalOmegaHeightOneModulesCore
public import Mathlib.RingTheory.DedekindDomain.Instances
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Algebra.Tower

/-! Canonical original number-field identification for the actual height-one fraction field.
Exact declaration bodies retained from the saved original fraction-field source,
with its broad norm import removed and private Rv abbreviation made explicit.
Verification status is recorded by source-bound receipts. This is a field bridge;
the original S6 reference-lattice comparison and descent remain separate. -/
@[expose] public section
noncomputable section
open NumberField
namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalHeightOnePrimeForFractionBridge : v.asIdeal.IsPrime := v.isPrime

/-- Match the native localization algebra used by `FractionRing.algEquiv` and
the actual local S6 receiver; no equality with the competing ambient lift is assumed. -/
local instance originalHeightOneFractionBridgeNativeAlgebra :
    Algebra (Localization.AtPrime v.asIdeal)
      (FractionRing (Localization.AtPrime v.asIdeal)) :=
  OreLocalization.instAlgebra

/-- The canonical algebraic generic field identification, *over
the original arithmetic base O_K*. This uses only the known
fraction-ring universality, with no chosen uniformizer or
generic-scaling constant. -/
noncomputable def originalHeightOneFractionEquiv :
    FractionRing (Localization.AtPrime v.asIdeal) ≃ₐ[𝓞 K] K :=
  (AlgEquiv.restrictScalars (𝓞 K)
    (FractionRing.algEquiv (Localization.AtPrime v.asIdeal) (FractionRing (𝓞 K)))).trans
      (FractionRing.algEquiv (𝓞 K) K)

/-- Exact normalization on every coefficient of the ORIGINAL
arithmetic base. This is what makes the generic reference
determinant comparison canonical, rather than a field isomorphism
up to an unspecified scalar. -/
@[simp] theorem originalHeightOneFractionEquiv_base (r : 𝓞 K) :
    originalHeightOneFractionEquiv v
      ((algebraMap (𝓞 K) (FractionRing (Localization.AtPrime v.asIdeal))) r) =
      (algebraMap (𝓞 K) K) r :=
  (originalHeightOneFractionEquiv v).commutes r

/-- In particular the generic-field identification is injective,
including on the coefficient field of each original S6 divisor
H0 determinant; no new generic section is killed. -/
theorem originalHeightOneFractionEquiv_injective :
    Function.Injective (originalHeightOneFractionEquiv v) :=
  (originalHeightOneFractionEquiv v).injective

/-- The same actual fraction-field identification is surjective.
The later determinant comparison can therefore transport every
original S6 chosen generic basis in both directions. -/
theorem originalHeightOneFractionEquiv_surjective :
    Function.Surjective (originalHeightOneFractionEquiv v) :=
  (originalHeightOneFractionEquiv v).surjective

end ArithCoh.Mumford.OriginalS6Divisor
