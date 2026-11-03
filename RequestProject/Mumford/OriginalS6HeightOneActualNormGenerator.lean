module

public import RequestProject.Mumford.OriginalS6HeightOneActualNormConjugacy

/-!
# Original Cartier Q2/Q1 positive norm on its REAL determinant generators

The preceding module defined the positive local original S6 norm
as TRANSPORT OF THE TRUE finite-Cartier-multiplication norm map,
then proved equality of that entire R_v-linear map with the
principal-ideal positive norm in the exact original Q1/Q2/B
determinant-lattice coordinates.

This file records the most concrete normalized endpoint:

For nonzero scalars delta_T,delta_P,delta_B defining the actual
principal modules span{delta_T}, span{delta_P}, span{delta_B},
the source generator is

    delta_T tensor (dual functional sending delta_P to 1),

and the target generator is

    delta_P tensor (dual functional sending delta_B to 1).

The normalized principal positive norm carries the first
generator to the second with EXACT coefficient one; this is a
theorem about the ACTUAL line equivalence, not a declaration
of a generic scalar.

Via the already constructed ORIGINAL S6 ideal-to-principal
equivalences, this specializes to the true original Cartier
Q2⊗Q1^dual and Q1⊗det(B)^dual lattices, and the true
localized geometric norm map sends their normalized
generators correctly.

The earlier scalar calculation then gives the *same* map's
nontrivial field-coordinate factor
 rho_v = delta_P²/(delta_T delta_B)
when both generators are represented using the ORIGINAL K
reference bases. The coefficient-one statement is in integral
local frame coordinates; rho_v is in the unchanged global
K-reference coordinates. They are compatible, not competing
normalizations.

Height-one choice/atlas coherence and global gluing are
separate Gate G1.9. We do not claim a global Mumford-13 map,
vertical divisor orders, metrics, or full DRR.

SOURCE-ONLY candidate. No compilation, Lake, Actions or audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.FiniteNormSquare
open scoped TensorProduct

namespace ArithCoh.Mumford.FiniteNormSquare

section PrincipalGenerator

variable {R K : Type*}
  [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K]

/-- The true normalized element of the positive source
I_T ⊗ Dual(I_P), with the P-dual normalized on delta_P. -/
noncomputable def principalPositiveSourceGenerator
    (δT δP : K) (hT : δT ≠ 0) (hP : δP ≠ 0) :
    principalDetLine (R := R) δT ⊗[R]
      Module.Dual R (principalDetLine (R := R) δP) :=
  positiveFrameTensor
    (principalDetFrame (R := R) δT hT).symm
    (principalDetFrame (R := R) δP hP).symm

/-- The actual principal quotient map preserves the normalized
source/target frame element with coefficient ONE, including
both contravariant dual factors. -/
theorem principalPositiveNormMap_generator
    (δT δP δB : K)
    (hT : δT ≠ 0) (hP : δP ≠ 0) (hB : δB ≠ 0) :
    principalPositiveNormMap (R := R) δT δP δB hT hP hB
      (principalPositiveSourceGenerator (R := R) δT δP hT hP) =
    principalPositiveSourceGenerator (R := R) δP δB hP hB := by
  have hs :
      (principalPositiveSourceCoordinates (R := R) δT δP hT hP)
        (principalPositiveSourceGenerator (R := R) δT δP hT hP) =
      ((1 : R) ⊗ₜ[R] (LinearMap.id : Module.Dual R R)) := by
    simpa only [principalPositiveSourceCoordinates,
      principalPositiveSourceGenerator, positiveSourceCoordinates]
      using (positiveSourceCoordinates_frame
        (principalDetFrame (R := R) δT hT).symm
        (principalDetFrame (R := R) δP hP).symm)
  have ht :
      (principalPositiveTargetCoordinates (R := R) δP δB hP hB)
        (principalPositiveSourceGenerator (R := R) δP δB hP hB) =
      ((1 : R) ⊗ₜ[R] (LinearMap.id : Module.Dual R R)) := by
    simpa only [principalPositiveTargetCoordinates,
      principalPositiveSourceCoordinates,
      principalPositiveSourceGenerator, positiveSourceCoordinates]
      using (positiveSourceCoordinates_frame
        (principalDetFrame (R := R) δP hP).symm
        (principalDetFrame (R := R) δB hB).symm)
  apply (principalPositiveTargetCoordinates (R := R) δP δB hP hB).injective
  simp only [principalPositiveNormMap, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply, hs, ht]

end PrincipalGenerator

end ArithCoh.Mumford.FiniteNormSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))

local instance originalPrime : v.asIdeal.IsPrime := v.isPrime

private abbrev Rv := originalBaseAtPrime C E a v

/-- The normalized generator of the literal original LOCALIZED
Q2 tensor inverse-Q1 determinant line. This is the ACTUAL
element under the proved original ideal/principal isomorphism. -/
noncomputable def originalS6Q2Q1LocalGenerator :
    originalQ2Q1PositiveLineAtPrime v C E a :=
  (originalQ2Q1ToPrincipal C E a v).symm
    (principalPositiveSourceGenerator (R := Rv C E a v)
      (originalOmegaSquaredQ2LocalScalar v C E a)
      (originalOmegaQ1LocalScalar v C E a)
      (originalOmegaSquaredQ2LocalScalar_ne_zero v C E a)
      (originalOmegaQ1LocalScalar_ne_zero v C E a))

/-- The corresponding normalized actual local norm target
Q1 tensor det(B)^dual in ORIGINAL S6 integral coordinates. -/
noncomputable def originalS6POverBLocalGenerator :
    originalNormPOverBLineAtPrime v C E a :=
  (originalPOverBToPrincipal C E a v).symm
    (principalPositiveSourceGenerator (R := Rv C E a v)
      (originalOmegaQ1LocalScalar v C E a)
      (originalCartierBLocalScalar v C E a)
      (originalOmegaQ1LocalScalar_ne_zero v C E a)
      (originalCartierBLocalScalar_ne_zero v C E a))

/-- The *genuine localized geometric positive norm* of the
actual original finite Cartier divisor takes the original
S6 Q2/Q1 normalized integral generator to the Q1/B target
normalized generator, with coefficient EXACTLY ONE.

This is obtained from the previously proved FULL MAP
conjugacy and the actual principal-generator theorem,
not from a Picard relation or guessed scalar correction. -/
theorem originalS6HeightOnePositiveNorm_generator :
    originalS6HeightOnePositiveNormOnQuotients C E a v
      (originalS6Q2Q1LocalGenerator C E a v) =
        originalS6POverBLocalGenerator C E a v := by
  rw [originalS6HeightOnePositiveNorm_conjugacy]
  unfold originalS6HeightOnePrincipalNormOnQuotients
    originalS6Q2Q1LocalGenerator originalS6POverBLocalGenerator
  simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    principalPositiveNormMap_generator]

end ArithCoh.Mumford.OriginalS6Divisor
