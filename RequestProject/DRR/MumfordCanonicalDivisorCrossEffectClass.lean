module

public import RequestProject.DRR.MumfordCanonicalDivisorSquare
public import RequestProject.DRR.Divisor.CurveCrossEffect

/-!
# DRR CP1: the canonical divisor cross-effect has the CORRECT Deligne sign

This is a separate regression using the original arithmetic CURVE and
the original geometric exact Cartier sequence. The line-valued CP1
producer is in MumfordCanonicalDivisorSquare; this file independently
computes the class of its source and target by the actual
curveLambda / lambdaClass_insertion proofs, not by defining
a desired Picard equality or assuming the Mumford relation.

Fix one effective canonical divisor E with
  omega(-E) ~= O
as an isomorphism of the original sheaves. The actual tensor
isomorphism derives omega²(-E) ~= omega without extra input.

The two original geometric insertions imply

  lambda(omega) = lambda(O) * Det H0(E, omega|E),
  lambda(omega²) = lambda(omega) * Det H0(E, omega²|E),

so their quotient gives the exact Deligne-pairing cross-effect

  B(omega,omega) =
    Det H0(E,omega²|E) * Det H0(E,omega|E)^(-1)

in Pic(O_K). Importantly, there is no factor of lambda(O), no
missing H1 and no inverse/sign mistake. This identity alone does
NOT give the intrinsic norm-valued Deligne pairing: the missing
map is the natural identification of the two ACTUAL quotient
determinant lines with the finite-flat norm of omega restricted
to E, and its independence under changing the canonical divisor.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.MumfordCanonicalDivisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)

private abbrev W := (omegaLine C).sheaf
private abbrev W2 := omegaSquaredSheaf C
private abbrev C0 := C.toProjectiveFlatRelativeCurve
private abbrev O := (unitLine C.toProjectiveFlatRelativeCurve).sheaf

/-- Actual finite divisor H0 determinant class for original omega. -/
noncomputable def omegaQuotientClass : CommRing.Pic (𝓞 K) := by
  letI := curve_restrict_H0_finite (C0 C) E (W C) (omegaLine C).rankOne
  exact modDet K
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (W C)) 0)

/-- Same actual finite divisor H0 determinant for original omega². -/
noncomputable def omegaSquaredQuotientClass : CommRing.Pic (𝓞 K) := by
  letI := curve_restrict_H0_finite (C0 C) E (W2 C)
    (omegaSquared_locallyRankOne C)
  exact modDet K
    (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj (W2 C)) 0)

variable (hCanon : twistDown E.ι (W C) ≅ O C)

/-- Exact original λ(omega) insertion, after replacing omega(-E)
by the original structure sheaf. This is derived from the
accepted geometric short exact sequence, not a class axiom. -/
theorem omegaLambda_insertion_class :
    curveLambda (C0 C) (W C) (omegaLine C).rankOne =
      curveLambda (C0 C) (O C)
        (unitLine (C0 C)).rankOne *
      omegaQuotientClass C E := by
  letI := curve_HR_finite (C0 C) (W C) (omegaLine C).rankOne 0
  letI := curve_HR_finite (C0 C) (W C) (omegaLine C).rankOne 1
  let hd := locallyRankOne_twistDown E.ι (W C)
    E.cartier (omegaLine C).rankOne
  letI := curve_HR_finite (C0 C) (twistDown E.ι (W C)) hd 0
  letI := curve_HR_finite (C0 C) (twistDown E.ι (W C)) hd 1
  have hInsertion := lambdaClass_insertion K E (W C) (omegaLine C).rankOne
  have hCanonClass := curveLambda_congr (C0 C) hCanon hd
    (unitLine (C0 C)).rankOne
  change curveLambda (C0 C) (W C) (omegaLine C).rankOne =
    curveLambda (C0 C) (twistDown E.ι (W C)) hd *
      omegaQuotientClass C E at hInsertion
  rw [hCanonClass] at hInsertion
  exact hInsertion

/-- Exact original λ(omega²) insertion, with its twist-down sheaf
comparison DERIVED from the same hCanon. -/
theorem omegaSquaredLambda_insertion_class :
    curveLambda (C0 C) (W2 C) (omegaSquared_locallyRankOne C) =
      curveLambda (C0 C) (W C) (omegaLine C).rankOne *
      omegaSquaredQuotientClass C E := by
  letI := curve_HR_finite (C0 C) (W2 C) (omegaSquared_locallyRankOne C) 0
  letI := curve_HR_finite (C0 C) (W2 C) (omegaSquared_locallyRankOne C) 1
  let hd := locallyRankOne_twistDown E.ι (W2 C)
    E.cartier (omegaSquared_locallyRankOne C)
  letI := curve_HR_finite (C0 C) (twistDown E.ι (W2 C)) hd 0
  letI := curve_HR_finite (C0 C) (twistDown E.ι (W2 C)) hd 1
  let hSquare := canonicalSquareTwistDownIso C E hCanon
  have hInsertion := lambdaClass_insertion K E (W2 C) (omegaSquared_locallyRankOne C)
  have hCanonClass := curveLambda_congr (C0 C) hSquare hd (omegaLine C).rankOne
  change curveLambda (C0 C) (W2 C) (omegaSquared_locallyRankOne C) =
    curveLambda (C0 C) (twistDown E.ι (W2 C)) hd *
      omegaSquaredQuotientClass C E at hInsertion
  rw [hCanonClass] at hInsertion
  exact hInsertion

/-- The original geometric Deligne cross-effect at omega, with
coefficient lambda(omega²) formed by the original sheaf tensor. -/
theorem omegaOmega_crossEffect_eq_quotientNormRatio :
    crossB (C0 C) (W C) (W C)
      (omegaLine C).rankOne (omegaLine C).rankOne =
      omegaSquaredQuotientClass C E *
        (omegaQuotientClass C E)⁻¹ := by
  have h1 := omegaLambda_insertion_class C E hCanon
  have h2 := omegaSquaredLambda_insertion_class C E hCanon
  change
      curveLambda (C0 C) (W2 C) (omegaSquared_locallyRankOne C) *
        curveLambda (C0 C) (O C) (unitLine (C0 C)).rankOne *
        (curveLambda (C0 C) (W C) (omegaLine C).rankOne)⁻¹ *
        (curveLambda (C0 C) (W C) (omegaLine C).rankOne)⁻¹ =
      omegaSquaredQuotientClass C E *
        (omegaQuotientClass C E)⁻¹
  rw [h2, h1]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end ArithCoh.DRR.MumfordCanonicalDivisor
