module

public import RequestProject.RelativeCanonical.ArithmeticExtAdjunctionBridge
public import RequestProject.Mumford.CriticalPathUnitSerre

/-!
# Original arithmetic Yoneda Ext dualizing determinant and integral Serre trace

This module ATTACHES the original regular-immersion top-Yoneda-Ext
adjunction to the project's actual S4/S6 arithmetic determinant
line of a fixed projective-flat lci arithmetic curve.

Input producers, already present:
1. `SerreLambda.SERRE_lambda`: actual integral determinant-line Serre
   trace, on the original S4/S6 finite Čech models;
2. `Mumford.CriticalPath.unitSerreLambdaEquiv`: the same original
   integral map, with the original geometric `omegaAdj C` as target;
3. `RelativeCanonical.arithmeticOriginalTopExtAdjunctionIso`: the
   sheaf isomorphism of `omegaAdj C` with the original normalized
   top-Yoneda-Ext descent tensor the actual projective O(-N-1).

The new endpoint is an ACTUAL O_K-LINEAR equivalence from the original
integral Hodge determinant lambda(O) to the determinant of cohomology
of the original Yoneda-Ext adjunction sheaf. The map is precisely the
old geometric residue-trace determinant followed by the functorial
map of the new original sheaf iso. No new trace, scalar, Picard
equality, arbitrary `hSerre` or Cech quasi-isomorphism is supplied.

This does not identify the line sheaf with an embedding-independent
Grothendieck dualizing object, compute the generic Mumford section
or its finite orders, or compare Quillen/Deligne norms.

SOURCE CANDIDATE: intentionally no Lean compilation, Actions, or
proof-dependency inspection.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.Mumford.CriticalPath

variable {K : Type} [Field K] [NumberField K]

/-- The actual arithmetic determinant of the original geometric
Yoneda top-Ext descent tensored with the original ambient O(-N-1):
the S4/S6 finite Čech models, rather than an unrelated rank-one
lattice, construct this determinant. -/
abbrev originalTopExtDualizingLambdaLine
    (C : LCIProjectiveFlatRelativeCurve K) :=
  arithmeticLambdaLine C
    (arithmeticOriginalTopExtAdjunction C)
    (arithmeticOriginalTopExtAdjunction_locallyRankOne C)

/-- Actual INTEGRAL determinant transport along the inverse of the
original sheaf-theoretic Ext/normal/canonical adjunction comparison:
the existing geometric omegaAdj determinant maps to the determinant
of the actual top-Ext dualizing descent sheaf. -/
def dualizingToOriginalTopExtLambda
    (C : LCIProjectiveFlatRelativeCurve K) :
    dualizingLambdaLine C ≃ₗ[𝓞 K]
      originalTopExtDualizingLambdaLine C :=
  arithmeticLambdaIsoMap C
    (omegaLine C).rankOne
    (arithmeticOriginalTopExtAdjunction_locallyRankOne C)
    (arithmeticOriginalTopExtAdjunctionIso C).symm

/-- The precise integral composite:
     lambda(O) --(original S6 geometric trace)-->
     lambda(omegaAdj) --(original Yoneda Ext comparison)-->
     lambda(original top Ext ⊗ projective omega).

Unlike a Picard-class identity, this is an actual equivalence
of ORIGINAL determinant modules over the ring of integers. -/
def originalTopExtUnitSerreLambdaEquiv
    (C : LCIProjectiveFlatRelativeCurve K) :
    structureLambdaLine C ≃ₗ[𝓞 K]
      originalTopExtDualizingLambdaLine C :=
  (unitSerreLambdaEquiv C).trans
    (dualizingToOriginalTopExtLambda C)

/-- The actual S6 trace-and-Ext comparison map is a bijection on
the *integral* determinant lines, not merely after tensoring K. -/
theorem originalTopExtUnitSerreLambdaEquiv_bijective
    (C : LCIProjectiveFlatRelativeCurve K) :
    Function.Bijective (originalTopExtUnitSerreLambdaEquiv C) :=
  (originalTopExtUnitSerreLambdaEquiv C).bijective

/-- The source-to-target composite is literally the original S6
unit/omega map followed by the genuine Ext-based adjunction map.
This is a normalization identity of the constructed maps. -/
theorem originalTopExtUnitSerreLambdaEquiv_apply
    (C : LCIProjectiveFlatRelativeCurve K) (x : structureLambdaLine C) :
    originalTopExtUnitSerreLambdaEquiv C x =
      dualizingToOriginalTopExtLambda C (unitSerreLambdaEquiv C x) := rfl

/-- Recover an original Hodge determinant section without selecting any
new trace normalization or arbitrary generic comparison scalar. -/
theorem originalTopExtUnitSerreLambdaEquiv_symm_apply
    (C : LCIProjectiveFlatRelativeCurve K) (x : structureLambdaLine C) :
    (originalTopExtUnitSerreLambdaEquiv C).symm
      ((originalTopExtUnitSerreLambdaEquiv C) x) = x :=
  (originalTopExtUnitSerreLambdaEquiv C).symm_apply_apply x

end ArithCoh.Mumford.CriticalPath
