module

public import RequestProject.Mumford.OriginalS6DivisorFiniteProjectiveNormModules
public import RequestProject.DRR.Divisor.NormMultiplicative

/-!
# Original canonical-divisor norm: independent sign/class consistency audit

The original S6 divisor inputs now have BOTH:

  (a) the actual local positive determinant-IDEAL map
      det T tensor det P^dual ~= det P tensor det B^dual;

  (b) the genuine GLOBAL finite projective coefficient modules
      B=Gamma(E,O_E), P=Gamma(E,omega|E),
      T=Gamma(E,omega^2|E), with real B-linear multiplication.

This file checks their positive-norm SIGN against the EXISTING
intrinsic geometric norm class `curveNormLine`, without using
any proposed Mumford conclusion as an input.

First, the actual geometric `H0`-to-chart transport proves that
the intrinsic norm class equals the norm class of the ORIGINAL
S6 coefficient section module P (and likewise for T).

Then the genuine multiplication equivalence
    P tensor_B P ~= T
and the already-proved `modDet_tensor_mul` establish

    Det_R(T) Det_R(B) = Det_R(P)^2

IN THE ORIGINAL arithmetic Picard formalism. Hence

    N_{E/S}(omega^2|E) = N_{E/S}(omega|E)^2.

Finally projectivity of these original modules identifies these
determinant classes with their original Steinitz classes. This is a
consistency check for the positive orientation of the new
local actual LINE map, not a replacement by Picard equality:
the global map-level identification of Q2/Q1 with N(omega|E)
remains the genuinely open next theorem.

No abstract norm comparison or Mumford section is postulated.
Source-only candidate. NO Lean/Lake/CI/kernel audit.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR ArithCoh.DRR.Divisor
open ArithCoh.DRR.MumfordCanonicalDivisor

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

local instance originalNormAlgebra : Algebra (𝓞 K) Γ(E.D, ⊤) :=
  originalCartierAlgebra C E

private abbrev B := Γ(E.D, ⊤)
private abbrev P := originalOmegaCoefficientModule C E a
private abbrev T := originalOmegaSquaredCoefficientModule C E a

/-- The intrinsic geometric finite-flat norm class of the original
dualizing sheaf agrees with the class of the ACTUAL original S6
omega|E quotient-section module P, not an arbitrary coefficient
module with the same Steinitz class. -/
theorem originalOmegaNormClass_eq_actualS6Coefficient :
    curveNormLine C.toProjectiveFlatRelativeCurve E
      (omegaLine C).sheaf (omegaLine C).rankOne =
    normClass (𝓞 K) (B C E) K (P C E a) := by
  haveI : Module.Finite (𝓞 K) (B C E) :=
    originalCartierAlgebra_finite C E
  haveI : Module.Finite (𝓞 K) (P C E a) :=
    originalOmegaCoefficient_finite C E a
  exact curveNormLine_eq_normClass C.toProjectiveFlatRelativeCurve E
    (fun _ => rfl) (omegaLine C).sheaf (omegaLine C).rankOne
      (originalOmegaCocycle C E a)
      (originalOmegaRestrictedChartIso C E a)

/-- The analogous true original S6 omega-squared quotient section
module T represents the intrinsic norm class of omega^2|E. -/
theorem originalOmegaSquaredNormClass_eq_actualS6Coefficient :
    curveNormLine C.toProjectiveFlatRelativeCurve E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C) =
    normClass (𝓞 K) (B C E) K (T C E a) := by
  haveI : Module.Finite (𝓞 K) (B C E) :=
    originalCartierAlgebra_finite C E
  haveI : Module.Finite (𝓞 K) (T C E a) :=
    originalOmegaSquaredCoefficient_finite C E a
  exact curveNormLine_eq_normClass C.toProjectiveFlatRelativeCurve E
    (fun _ => rfl) (omegaSquaredSheaf C)
      (omegaSquared_locallyRankOne C)
      (originalOmegaSquaredCocycle C E a)
      (originalOmegaSquaredRestrictedChartIso C E a)

/-- The TRUE original geometric multiplication P tensor_B P ~= T
gives exactly the POSITIVE determinant identity in Pic(O_K):

    det T * det B = det P * det P.

Every finite/projective/invertible hypothesis is deduced from the
original actual divisor, and multiplication is the constructed
original omega chart-section operation. No norm formula is an input. -/
theorem originalOmegaSquared_modDet_positive :
    modDet (R := 𝓞 K) K (T C E a) *
        modDet (R := 𝓞 K) K (B C E) =
      modDet (R := 𝓞 K) K (P C E a) *
        modDet (R := 𝓞 K) K (P C E a) := by
  haveI : Module.Finite (𝓞 K) (B C E) :=
    originalCartierAlgebra_finite C E
  haveI : Module.Finite (𝓞 K) (P C E a) :=
    originalOmegaCoefficient_finite C E a
  haveI : Module.Finite (𝓞 K) (T C E a) :=
    originalOmegaSquaredCoefficient_finite C E a
  haveI : Module.Invertible (B C E) (P C E a) :=
    originalOmegaCoefficient_invertible C E a
  let m := originalOmegaCoefficientMultiplication C E a
  haveI : Module.Finite (𝓞 K) ((P C E a) ⊗[B C E] (P C E a)) :=
    Module.Finite.equiv (m.symm.restrictScalars (𝓞 K))
  have h := modDet_tensor_mul (R := 𝓞 K) (B := B C E)
    K (P C E a) (P C E a)
  rw [modDet_congr K (m.restrictScalars (𝓞 K))] at h
  exact h

/-- The intrinsic norm class of the original squared differential
is the SQUARE of the intrinsic norm of the original differential.
Its proof uses the same actual original S6 multiplication, not
the reverse-sign cross effect. -/
theorem originalOmegaSquaredNormClass_positive :
    curveNormLine C.toProjectiveFlatRelativeCurve E
      (omegaSquaredSheaf C) (omegaSquared_locallyRankOne C) =
      curveNormLine C.toProjectiveFlatRelativeCurve E
        (omegaLine C).sheaf (omegaLine C).rankOne *
      curveNormLine C.toProjectiveFlatRelativeCurve E
        (omegaLine C).sheaf (omegaLine C).rankOne := by
  haveI : Module.Finite (𝓞 K) (B C E) :=
    originalCartierAlgebra_finite C E
  haveI : Module.Finite (𝓞 K) (P C E a) :=
    originalOmegaCoefficient_finite C E a
  haveI : Module.Finite (𝓞 K) (T C E a) :=
    originalOmegaSquaredCoefficient_finite C E a
  haveI : Module.Invertible (B C E) (P C E a) :=
    originalOmegaCoefficient_invertible C E a
  have m := originalOmegaCoefficientMultiplication C E a
  haveI : Module.Finite (𝓞 K) ((P C E a) ⊗[B C E] (P C E a)) :=
    Module.Finite.equiv (m.symm.restrictScalars (𝓞 K))
  rw [originalOmegaNormClass_eq_actualS6Coefficient,
    originalOmegaSquaredNormClass_eq_actualS6Coefficient]
  calc
    normClass (𝓞 K) (B C E) K (T C E a) =
      normClass (𝓞 K) (B C E) K
        ((P C E a) ⊗[B C E] (P C E a)) :=
      (normClass_congr (R := 𝓞 K) (B := B C E) (K := K)
        (m.restrictScalars (𝓞 K))).symm
    _ = _ := normClass_tensor (R := 𝓞 K) (B := B C E)
      K (P C E a) (P C E a)

/-- The intrinsic geometric norm Picard class of omega|E matches the
actual original projective Steinitz classes of the two finite-flat
modules P and B. This confirms the orientation of the localized
Q2/Q1-positive norm target. -/
theorem originalOmegaNormClass_eq_originalSteinitz :
    curveNormLine C.toProjectiveFlatRelativeCurve E
      (omegaLine C).sheaf (omegaLine C).rankOne =
        stClass (𝓞 K) K (P C E a) *
          (stClass (𝓞 K) K (B C E))⁻¹ := by
  haveI : Module.Finite (𝓞 K) (B C E) :=
    originalCartierAlgebra_finite C E
  haveI : Module.Finite (𝓞 K) (P C E a) :=
    originalOmegaCoefficient_finite C E a
  haveI : Module.Projective (𝓞 K) (B C E) :=
    originalCartierAlgebra_projective C E
  haveI : Module.Projective (𝓞 K) (P C E a) :=
    originalOmegaCoefficient_projective C E a
  rw [originalOmegaNormClass_eq_actualS6Coefficient, normClass,
    modDet_of_projective, modDet_of_projective]

end ArithCoh.Mumford.OriginalS6Divisor
