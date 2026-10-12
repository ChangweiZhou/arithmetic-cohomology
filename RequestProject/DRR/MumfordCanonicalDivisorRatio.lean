module

public import RequestProject.DRR.MumfordCanonicalDivisorCrossEffectClass
public import RequestProject.DRR.MumfordCanonicalDivisorSquare
public import RequestProject.DRR.PairingMaps.Evaluation

/-!
# DRR CP1: the ORIGINAL lambda(O)/lambda(omega²) ratio is the concrete target

The preceding construction produces a genuine S6 cross-effect map
from four original determinant-line factors, after Serre duality,
to the original divisor's quotient determinant ratio.

This file cancels the two inverse copies of the SAME original
structure-sheaf determinant using the ACTUAL canonical evaluation
map of its invertible O_K-module. No rational basis, Picard class
equality or Mumford comparison is supplied.

The result is a direct INTEGRAL geometric isomorphism

  lambda(O) tensor lambda(omega²)^vee
     ~= Det H0(D,omega²|D)^vee tensor Det H0(D,omega|D),

constructed ONLY from the original relative curve C, one effective
canonical-divisor presentation omega(-D) ~= O, the two actual S6
Cartier insertions, the integral trace-based Serre determinant
isomorphism and the natural dual evaluation map.

This gives a faithful realization of the inverse Deligne
cross-effect of omega on the actual original determinant lattices.
It does NOT yet identify the RHS with the *intrinsic*
Deligne-pairing line, prove independence of the chosen canonical
divisor, nor construct the exponent-13 Mumford section. All those
remain explicit CP1 obligations.
-/

@[expose] public section
noncomputable section

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Mumford.CriticalPath

namespace ArithCoh.DRR.MumfordCanonicalDivisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- EXACTLY the original S6 structure-sheaf determinant line
tensored with the dual of the original omega-squared determinant.
This is the inverse lambda ratio appearing in geometric DRR. -/
abbrev originalInverseOmegaSquareRatio :=
  structureLambdaLine C ⊗[𝓞 K]
    Module.Dual (𝓞 K) (omegaSquaredLambdaLine C)

/-- The Serre-normalized four-factor cross-effect is canonically
identified with the original two-factor ratio. The two extra
lambda(O) factors cancel by the native evaluation of the same
invertible O_K-module, not by choice of a generator. -/
noncomputable def cancelOriginalUnitFactors :
    serreNormalizedCrossEffectLine C ≃ₗ[𝓞 K]
      originalInverseOmegaSquareRatio C :=
  (TensorProduct.congr
    (LinearEquiv.refl (𝓞 K) (originalInverseOmegaSquareRatio C))
    (Module.Invertible.linearEquiv (𝓞 K) (structureLambdaLine C))).trans
      (TensorProduct.rid (𝓞 K) (originalInverseOmegaSquareRatio C))

variable (E : RelEffCartierDivisor C.f)
  (hCanon : twistDown E.ι (omegaLine C).sheaf ≅
    (unitLine C.toProjectiveFlatRelativeCurve).sheaf)

/-- ACTUAL CP1 geometric determinant ratio map, with zero artificial
line comparisons and only ONE explicit geometric presentation.

It derives the tensor-square presentation internally; the quotient
lines come from the same original finite Cartier divisor and the
accepted S6 finite integral determinant model. -/
noncomputable def originalCanonicalDivisorRatio :
    originalInverseOmegaSquareRatio C ≃ₗ[𝓞 K]
      (Module.Dual (𝓞 K) (omegaSquaredDivisorQuotient C E) ⊗[𝓞 K]
        omegaDivisorQuotient C E) :=
  (cancelOriginalUnitFactors C).symm.trans
    (actualSerreNormalizedCanonicalCrossEffect C E hCanon)

/-- The map is EXACTLY the composite of the original two S6
Cartier insertion maps, the original Serre trace and canonical
evaluation. This equality fixes its normalization data. -/
theorem originalCanonicalDivisorRatio_def :
    originalCanonicalDivisorRatio C E hCanon =
      (cancelOriginalUnitFactors C).symm.trans
        ((serreNormalizeCrossEffect C).trans
          (canonicalDivisorCrossEffect C E hCanon
            (canonicalSquareTwistDownIso C E hCanon))) :=
  rfl

/-- The preceding original ratio map is a genuine integral
linear equivalence on the original determinant and divisor lattices.
Neither torsion nor the original middle H¹ was discarded. -/
theorem originalCanonicalDivisorRatio_bijective :
    Function.Bijective (originalCanonicalDivisorRatio C E hCanon) :=
  (originalCanonicalDivisorRatio C E hCanon).bijective

end ArithCoh.DRR.MumfordCanonicalDivisor
