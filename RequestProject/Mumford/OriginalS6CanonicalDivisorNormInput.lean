module

public import RequestProject.Mumford.OriginalOmegaDivisorChartsCore

public import RequestProject.Mumford.OriginalS6DivisorSectionCoordinates

/-!
# Original canonical divisor quotient: actual omega / omega-squared chart norm input

The original S6 Mumford canonical-divisor construction has two integral
quotient determinant lattices:

  Q1 = det H0(E, omega|E),
  Q2 = det H0(E, (omega tensor omega)|E).

The original finite-divisor norm machinery already multiplies genuine
chart sections. This module constructs the SAME chart sections from one
finite affine frame atlas of the original geometric sheaf omega on C.X.

1. The first chart is the actual pullback of omega|E.
2. The second chart is the actual pullback of omega-squared|E, using
   the SAME frame atlas twice (not an unrelated tensor presentation).
3. The product cocycle and its transition identity yield a genuine
   B-linear product-section equivalence P tensor_B P = T.
4. S6 `IntegralDeterminantData` is pulled back through the TWO
   original geometric sheaf and H0 equivalences, retaining precisely
   the original Q1 and Q2 integral lattices, including the S6 model
   conventions.

There is NO supplied norm map, generic Mumford isomorphism, or Picard
equality. The only auxiliary parameter in the lower-level construction
is a finite geometric frame atlas; an explicit producer constructs such
an atlas from the original proper curve.

The remaining genuinely difficult arrow is to compare the *global*
projective S6 determinant ideal lattices with the local top exterior
determinant norm square and descend the local equivalences, proving
independence of the atlas and the appropriate graded signs.

SOURCE-ONLY, NO Lean compilation or CI/axiom audit.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.SerreLambda ArithCoh.Geom
open scoped TensorProduct

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

private noncomputable def geometricDivisorAlgebra :
    Algebra (𝓞 K) Γ(E.D, ⊤) :=
  (baseHom (E.ι ≫ C.f)).toAlgebra

local instance : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  geometricDivisorAlgebra C E

variable (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- This is the ORIGINAL S6 Q1 determinant, in the actual pulled-back
omega chart-section module. No determinant scalar was introduced. -/
noncomputable def originalOmegaQuotientChartData :
    IntegralDeterminantData (𝓞 K) K
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule (originalDivisorOpens C E a)
          (originalOmegaCocycle C E a), ⊤)) :=
  originalQuotientChartSectionsData C E
    (omegaLine C).sheaf (omegaLine C).rankOne
    (originalOmegaCocycle C E a)
    (originalOmegaRestrictedChartIso C E a)

/-- This is the ORIGINAL S6 Q2 determinant, in the actual
omega-squared chart-section module on the SAME divisor. -/
noncomputable def originalOmegaSquaredQuotientChartData :
    IntegralDeterminantData (𝓞 K) K
      (RestrictScalars (𝓞 K) Γ(E.D, ⊤)
        Γ(chartModule (originalDivisorOpens C E a)
          (originalOmegaSquaredCocycle C E a), ⊤)) :=
  originalQuotientChartSectionsData C E
    (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)
    (originalOmegaSquaredCocycle C E a)
    (originalOmegaSquaredRestrictedChartIso C E a)

/-- The algebraic S6 quotient Q1 is literally the lattice of the
original canonical divisor chart determinant data. -/
@[simp] theorem originalOmegaQuotientChartData_lattice :
    (originalOmegaQuotientChartData C E a).lattice =
      omegaDivisorQuotient C E := rfl

/-- The omega-squared S6 quotient Q2 is likewise the original lattice,
with no replacement determinant normalization. -/
@[simp] theorem originalOmegaSquaredQuotientChartData_lattice :
    (originalOmegaSquaredQuotientChartData C E a).lattice =
      omegaSquaredDivisorQuotient C E := rfl

end ArithCoh.Mumford.OriginalS6Divisor

/-! Uncompiled compatibility facade: original imports and unmoved declarations retained; focused core declarations re-exported above. -/
