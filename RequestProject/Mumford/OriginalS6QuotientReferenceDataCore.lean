module

public import RequestProject.DRR.Divisor.NativeCartierH0DeterminantCore
public import RequestProject.DRR.OriginalOmegaCarriersCore

/-! The original fixed global quotient determinant-data recipe and its literal
omega/omega-squared quotient lattices, isolated from broad insertion facades.
Verification status is recorded by source-bound receipts. No local basis or
comparison scalar replaces the original canBasis/reindex coordinates. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.MumfordCanonicalDivisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Original declaration from MumfordCanonicalDivisorCrossEffect. -/
abbrev omegaDivisorQuotient :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (omegaLine C).sheaf (hN := (omegaLine C).rankOne)).lattice

/-- Original squared-differential quotient for the same Cartier divisor. -/
abbrev omegaSquaredDivisorQuotient :=
  (curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E
    (omegaSquaredSheaf C) (hN := omegaSquared_locallyRankOne C)).lattice

end ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

/-- Original declaration from OriginalS6DivisorSectionCoordinates. Its selected
K-generic basis is the exact retained original quotient-data recipe. -/
noncomputable def originalQuotientH0Data (N : C.X.Modules)
    (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom (E.ι ≫ C.f))
        ((Scheme.Modules.pullback E.ι).obj N) 0) :=
  curveAcyclicQuotientData C.toProjectiveFlatRelativeCurve E N (hN := hN)

/-- Literal identification of the original omega quotient lattice. -/
theorem omegaQuotient_eq_originalS6H0Data :
    omegaDivisorQuotient C E =
      (originalQuotientH0Data C E (omegaLine C).sheaf
        (omegaLine C).rankOne).lattice := rfl

/-- Literal identification of the original squared-omega quotient lattice. -/
theorem omegaSquaredQuotient_eq_originalS6H0Data :
    omegaSquaredDivisorQuotient C E =
      (originalQuotientH0Data C E
        (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C)).lattice := rfl

end ArithCoh.Mumford.OriginalS6Divisor
