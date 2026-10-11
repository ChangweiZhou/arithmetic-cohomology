module

public import RequestProject.SerreLambda.ArithmeticSerreCanonical
public import RequestProject.DRR.HorizontalIteration.RelativeRR

/-!
# Critical-path CP1: the actual integral Serre identification of λ(O) and λ(ω)

The corrected Mumford comparison requires the original Hodge determinant
λ(O_X), not a fresh abstract fractional lattice. The repository already
proves an integral trace-induced Serre determinant map on its original
S4/S6 finite models, and an explicit **geometric** sheaf isomorphism
between the Serre target of O_X and ω_X.

This module composes precisely those two existing maps. Its result is
an actual O_K-linear equivalence

  det Rπ_* O_X  ≃ det Rπ_* ω_X

on the project's original arithmetic determinant lines, not a Picard
class equation, a generic choice of basis, or an assumed isomorphism.

This constructs one actual map needed for CP1 from the original curve,
rather than supplying a comparison as a new hypothesis. It does NOT construct the
generic Mumford isomorphism λ(O)^12 -> <ω,ω> ⊗ O(Δ), and claims no
trivialization or global Mumford result.

No new geometric data or hypotheses are provided by the caller.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.Mumford.CriticalPath

variable {K : Type} [Field K] [NumberField K]

/-- The actual arithmetic determinant line of the structure sheaf,
using the accepted finite Čech models and original determinant
lattice, with no new or chosen comparison object. -/
abbrev structureLambdaLine (C : LCIProjectiveFlatRelativeCurve K) :=
  arithmeticLambdaLine C
    (unitLine C.toProjectiveFlatRelativeCurve).sheaf
    (unitLine C.toProjectiveFlatRelativeCurve).rankOne

/-- The actual arithmetic determinant line of the geometric dualizing
sheaf, with its adjunction-constructed locally rank-one structure. -/
abbrev dualizingLambdaLine (C : LCIProjectiveFlatRelativeCurve K) :=
  arithmeticLambdaLine C (omegaLine C).sheaf (omegaLine C).rankOne

/-- Genuine **integral line isomorphism** from the structure-sheaf
determinant to the dualizing-sheaf determinant. It is the accepted
trace-based Serre map followed by the accepted *sheaf* adjunction
comparison `serreUnitIso`. No free scalar, Picard equality or
dualizing-data structure is introduced. -/
noncomputable def unitSerreLambdaEquiv (C : LCIProjectiveFlatRelativeCurve K) :
    structureLambdaLine C ≃ₗ[𝓞 K] dualizingLambdaLine C :=
  (SERRE_lambda C
      (unitLine C.toProjectiveFlatRelativeCurve).sheaf
      (unitLine C.toProjectiveFlatRelativeCurve).rankOne).trans
    (arithmeticLambdaIsoMap C
      (arithmeticSerreTarget_locallyRankOne C
        (unitLine C.toProjectiveFlatRelativeCurve).sheaf
        (unitLine C.toProjectiveFlatRelativeCurve).rankOne)
      (omegaLine C).rankOne
      (serreUnitIso C))

/-- The actual map is a bijection on the *integral* model lines.
In particular the Hodge-versus-dualizing comparison does not depend
on a noncanonical equivalence after extension to the fraction field. -/
theorem unitSerreLambdaEquiv_bijective (C : LCIProjectiveFlatRelativeCurve K) :
    Function.Bijective (unitSerreLambdaEquiv C) :=
  (unitSerreLambdaEquiv C).bijective

/-- A left-inverse of the genuine integral map on original lines. -/
@[simp] theorem unitSerreLambdaEquiv_symm_apply (C : LCIProjectiveFlatRelativeCurve K)
    (x : structureLambdaLine C) :
    (unitSerreLambdaEquiv C).symm ((unitSerreLambdaEquiv C) x) = x :=
  (unitSerreLambdaEquiv C).symm_apply_apply x

end ArithCoh.Mumford.CriticalPath
