module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0Projective
public import RequestProject.SerreLambda.ArithmeticSerreDeterminant
public import RequestProject.DRR.InsertionMaps.DeterminantDataPullback

/-!
# The SAME original integral determinant lattice of the total Cartier quotient

The supported-sheaf cohomology of the ORIGINAL total quotient Q_{E,F}(N)
has now been proved in SOURCE:
  H1(X,Q_{E,F}(N)) = 0,
  H0(X,Q_{E,F}(N)) finite projective over O_K.

The sheaf-to-unchanged S6 Cech H0 equivalence
`commonCechTruncationH0` is constructed elsewhere in the repo.
We use it here, not a new finite model or a generic class equality.

The original geometric H0 determinant data is formed by the repository's
existing `integralDeterminantData` constructor. Pulling it back along
the ORIGINAL Cech equivalence constructs determinant data for the SAME
unchanged S6 `TwoTermH0 (commonCechTruncation C Q)`.

Its integral lattice is by DEFINITION THE SAME lattice as the
geometric total quotient H0. Thus E/F and F/E insertion comparisons
will have one fixed genuine middle quotient determinant lattice,
not separately chosen comparison scalars. The actual two original
H0 filtration determinant maps and their signed/Koszul comparison
are still mathematically separate work.

No new complete CUBE or final DRR claim; all source candidates uncompiled.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL total double-supported cohomology H0 determinant data
uses geometric H0 and the proven original finite-flat-supported
finiteness, not cohomology of an arbitrary affine restriction. -/
def originalDoubleSupportedH0DetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom C.f)
        (originalDoubleSupportedQuotient C E F N) 0) := by
  haveI := originalDoubleSupportedH0_finite C E F N hN
  exact integralDeterminantData (𝓞 K) K
    (HR (baseHom C.f)
      (originalDoubleSupportedQuotient C E F N) 0)

/-- ORIGINAL unchanged S6 total quotient H0 is finite over O_K,
proved by the original H0 equivalence with the newly
finite-projective original global geometric total quotient H0. -/
theorem originalDoubleSupportedS6H0_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  haveI := originalDoubleSupportedH0_finite C E F N hN
  exact Module.Finite.equiv
    (commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N)).symm

/-- ORIGINAL unchanged S6 total supported quotient H0 is also
PROJECTIVE over O_K, via the same actual H0 comparison. -/
theorem originalDoubleSupportedS6H0_projective
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Projective (𝓞 K)
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) := by
  haveI := originalDoubleSupportedH0_projective C E F N hN
  exact Module.Projective.of_equiv
    (commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N)).symm

/-- The ORIGINAL total-quotient S6 H0 determinant data is the
geometric H0 determinant data pulled back along the EXISTING
canonical S6 H0 equivalence, not an independently chosen lattice. -/
def originalDoubleSupportedS6H0DetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) :=
  (originalDoubleSupportedH0DetData C E F N hN).pullback
    (commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N))

/-- The S6 total-quotient determinant lattice is LITERALLY identical
to the original geometric H0 lattice under the canonical pullback
normalization. This is equality of actual O_K-submodules of K,
not of Picard classes or determinant degrees. -/
@[simp] theorem originalDoubleSupportedS6H0DetData_lattice
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedS6H0DetData C E F N hN).lattice =
      (originalDoubleSupportedH0DetData C E F N hN).lattice := rfl

end ArithCoh.DRR.Divisor
