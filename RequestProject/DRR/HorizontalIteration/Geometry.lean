module

public import RequestProject.DRR.OriginalOmegaCarriersCore

public import RequestProject.DRR.Divisor.NormLineTensor

/-!
# Actual horizontal twists and their determinant recurrences

The objects here are locally rank-one sheaves on a projective flat arithmetic
curve. Positive twists use the proved chart construction of `N(D)`; negative
twists use the actual kernel of restriction to `D`. No Riemann--Roch or
Mumford relation is assumed.

The determinant `baseDet` of `H⁰(D, O_D)` is retained. Omitting it would confuse
the norm line with the determinant of the restricted sheaf.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K]

variable (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)

def CurveLine.up (N : CurveLine C) : CurveLine C :=
  ⟨twistUp C E N.sheaf N.rankOne, twistUp_locallyRankOne C E N.sheaf N.rankOne⟩

def CurveLine.down (N : CurveLine C) : CurveLine C :=
  ⟨twistDown E.ι N.sheaf, locallyRankOne_twistDown E.ι N.sheaf E.cartier N.rankOne⟩

def CurveLine.lambda (N : CurveLine C) : CommRing.Pic (𝓞 K) :=
  curveLambda C N.sheaf N.rankOne

def CurveLine.norm (N : CurveLine C) : CommRing.Pic (𝓞 K) :=
  curveNormLine C E N.sheaf N.rankOne

/-- The determinant of the actual finite module `H⁰(D, O_D)`. -/
def baseDet : CommRing.Pic (𝓞 K) :=
  haveI := curve_unit_H0_finite C E
  modDet K (HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0)

/-- The inverse norm of `O(-D)|_D`, hence the norm of `O(D)|_D`. -/
def selfNorm : CommRing.Pic (𝓞 K) :=
  (curveNormLine C E (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf))
    (locallyRankOne_twistDownUnit E))⁻¹

/-- Recover the restricted determinant from the norm line, including `baseDet`. -/
theorem restrictDet_eq (N : CurveLine C) :
    haveI := curve_restrict_H0_finite C E N.sheaf N.rankOne
    modDet K (HR (baseHom (E.ι ≫ C.f))
      ((Scheme.Modules.pullback E.ι).obj N.sheaf) 0) =
      N.norm C E * baseDet C E := by
  unfold CurveLine.norm curveNormLine normLineClass baseDet
  simp only [mul_assoc, inv_mul_cancel, mul_one]

/-- The positive normal factor is independent of the chosen common frames. -/
theorem norm_upUnit (N : CurveLine C) :
    curveNormLine C E (twistUpUnit C E N.sheaf N.rankOne)
      (twistUpUnit_locallyRankOne C E N.sheaf N.rankOne) = selfNorm C E := by
  have h := curveNormLine_twistUpUnit_mul_twistDownUnit C E N.sheaf N.rankOne
  exact (eq_inv_iff_mul_eq_one).mpr h

/-- Restriction to `D` of a positive twist multiplies the norm by `selfNorm`. -/
theorem norm_up (N : CurveLine C) :
    (N.up C E).norm C E = N.norm C E * selfNorm C E := by
  unfold CurveLine.norm CurveLine.up
  rw [← curveNormLine_congr C E (twistUpTensorIso C E N.sheaf N.rankOne)
    (sheafTensor_locallyRankOne _ _
      (twistUpUnit_locallyRankOne C E N.sheaf N.rankOne) N.rankOne),
    curveNormLine_tensor C E _ _ (twistUpUnit_locallyRankOne C E N.sheaf N.rankOne)
      N.rankOne, norm_upUnit]
  exact mul_comm _ _

/-- Restriction to `D` of a negative twist uses the inverse normal factor. -/
theorem norm_down (N : CurveLine C) :
    (N.down C E).norm C E = N.norm C E * (selfNorm C E)⁻¹ := by
  unfold CurveLine.norm CurveLine.down
  rw [← curveNormLine_congr C E (twistDownTensorIso E.ι N.sheaf N.rankOne)
    (sheafTensor_locallyRankOne _ _ (locallyRankOne_twistDownUnit E) N.rankOne),
    curveNormLine_tensor C E _ _ (locallyRankOne_twistDownUnit E) N.rankOne]
  simp only [selfNorm, inv_inv]
  exact mul_comm _ _

/-- Positive insertion, derived from the actual cohomology exact sequence. -/
theorem lambda_up (N : CurveLine C) :
    (N.up C E).lambda C = N.lambda C * N.norm C E * selfNorm C E * baseDet C E := by
  haveI := curve_restrict_H0_finite C E (twistUp C E N.sheaf N.rankOne)
    (twistUp_locallyRankOne C E N.sheaf N.rankOne)
  have h := curveLambda_twistUp C E N.sheaf N.rankOne
  have hd := restrictDet_eq C E (N.up C E)
  change modDet K (HR (baseHom (E.ι ≫ C.f))
    ((Scheme.Modules.pullback E.ι).obj (twistUp C E N.sheaf N.rankOne)) 0) = _ at hd
  rw [hd] at h
  change (N.up C E).lambda C = N.lambda C * ((N.up C E).norm C E * baseDet C E) at h
  rw [norm_up] at h
  simpa only [mul_assoc] using h

/-- Negative insertion retains the determinant of `O_D` as well. -/
theorem lambda_down (N : CurveLine C) :
    (N.down C E).lambda C = N.lambda C * (N.norm C E)⁻¹ * (baseDet C E)⁻¹ := by
  haveI := curve_HR_finite C N.sheaf N.rankOne 0
  haveI := curve_HR_finite C N.sheaf N.rankOne 1
  haveI := curve_HR_finite C (twistDown E.ι N.sheaf) (N.down C E).rankOne 0
  haveI := curve_HR_finite C (twistDown E.ι N.sheaf) (N.down C E).rankOne 1
  have h := lambdaClass_insertion K E N.sheaf N.rankOne
  rw [restrictDet_eq C E N] at h
  change N.lambda C = (N.down C E).lambda C * (N.norm C E * baseDet C E) at h
  rw [h]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- One positive twist followed by one negative twist gives an actual sheaf isomorphism. -/
def downUpIso (N : CurveLine C) : (N.up C E |>.down C E).sheaf ≅ N.sheaf :=
  twistDown_twistUp_iso C E N.sheaf N.rankOne

end ArithCoh.DRR.HorizontalIteration

/-! Uncompiled compatibility facade: original imports and unmoved declarations retained;
original carrier declarations re-exported from OriginalOmegaCarriersCore. -/
