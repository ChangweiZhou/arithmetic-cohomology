module

public import RequestProject.DRR.OriginalOmegaCarriersCore

public import RequestProject.DRR.HorizontalIteration.Iteration
public import RequestProject.DRR.HorizontalIteration.Serre
public import RequestProject.DRR.HorizontalIteration.TensorCancellation

/-!
# Geometric relative DRR along a horizontal Cartier divisor

The adjunction relation `b² = (s Norm_D(ω))⁻¹` is derived from the existing
geometric Serre trace and actual positive/negative insertion sequences.
It yields relative determinant Riemann--Roch for every repeated horizontal
twist, with an arbitrary initial line bundle. There is no assumed CUBE,
Serre symmetry, DRR equality, or Mumford normalization.

The conclusion is in `Pic O_K`. Canonical determinant-line maps, their
coherence, arbitrary line bundles not represented by these twists, and
the independent absolute Mumford normalization are outside this theorem.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor

namespace ArithCoh.DRR.HorizontalIteration

variable {K : Type} [Field K] [NumberField K]

def unitLine (C : ProjectiveFlatRelativeCurve K) : CurveLine C :=
  ⟨SheafOfModules.unit C.X.ringCatSheaf, locallyRankOne_unit C.X⟩

def serreUnitIso (C : LCIProjectiveFlatRelativeCurve K) :
    arithmeticSerreTarget C (unitLine C.toProjectiveFlatRelativeCurve).sheaf
      (unitLine C.toProjectiveFlatRelativeCurve).rankOne ≅ (omegaLine C).sheaf :=
  sheafTensorIso (Iso.refl _) lineInverseUnitIso ≪≫ sheafTensorRightUnitIso _

def serreUpUnitIso (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (N : CurveLine C.toProjectiveFlatRelativeCurve) :
    arithmeticSerreTarget C (twistUpUnit C.toProjectiveFlatRelativeCurve E N.sheaf N.rankOne)
      (twistUpUnit_locallyRankOne C.toProjectiveFlatRelativeCurve E N.sheaf N.rankOne) ≅
      (omegaLine C |>.down C.toProjectiveFlatRelativeCurve E).sheaf :=
  sheafTensorIso (Iso.refl _) (lineInverseUpUnitIso C.toProjectiveFlatRelativeCurve E N) ≪≫
    tensorCommLineIso _ _ (omegaAdj_locallyRankOne C) E.cartier ≪≫
    twistDownIdealTensorIso E.ι _ (omegaAdj_locallyRankOne C)

/-- Actual geometric Serre duality identifies the two structure determinants. -/
theorem lambda_omega (C : LCIProjectiveFlatRelativeCurve K) :
    (omegaLine C).lambda C.toProjectiveFlatRelativeCurve =
      (unitLine C.toProjectiveFlatRelativeCurve).lambda C.toProjectiveFlatRelativeCurve := by
  have h := curveLambda_arithmeticSerre C (unitLine C.toProjectiveFlatRelativeCurve).sheaf
    (unitLine C.toProjectiveFlatRelativeCurve).rankOne
  rw [curveLambda_congr C.toProjectiveFlatRelativeCurve (serreUnitIso C)
    (arithmeticSerreTarget_locallyRankOne C _ _) (omegaLine C).rankOne] at h
  exact h

/-- Adjunction is proved from actual Serre duality and the two insertion sequences. -/
theorem horizontal_adjunction (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    baseDet C.toProjectiveFlatRelativeCurve E ^ 2 =
      (selfNorm C.toProjectiveFlatRelativeCurve E *
        (omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹ := by
  let C' := C.toProjectiveFlatRelativeCurve
  let O := unitLine C'
  let U : CurveLine C' :=
    ⟨twistUpUnit C' E O.sheaf O.rankOne, twistUpUnit_locallyRankOne C' E O.sheaf O.rankOne⟩
  have hS := curveLambda_arithmeticSerre C U.sheaf U.rankOne
  rw [curveLambda_congr C' (serreUpUnitIso C E O)
    (arithmeticSerreTarget_locallyRankOne C U.sheaf U.rankOne)
    (omegaLine C |>.down C' E).rankOne] at hS
  change (omegaLine C |>.down C' E).lambda C' = U.lambda C' at hS
  have hU := curveLambda_twistUpUnit C' E O.sheaf O.rankOne
  have hd := restrictDet_eq C' E U
  haveI := curve_restrict_H0_finite C' E (twistUpUnit C' E O.sheaf O.rankOne)
    (twistUpUnit_locallyRankOne C' E O.sheaf O.rankOne)
  change modDet K (HR (baseHom (E.ι ≫ C'.f))
    ((Scheme.Modules.pullback E.ι).obj (twistUpUnit C' E O.sheaf O.rankOne)) 0) = _ at hd
  rw [hd] at hU
  change U.lambda C' = O.lambda C' * (U.norm C' E * baseDet C' E) at hU
  have hNorm : U.norm C' E = selfNorm C' E := norm_upUnit C' E O
  rw [hNorm] at hU
  rw [lambda_down, lambda_omega, hU] at hS
  have h : ((omegaLine C).norm C' E)⁻¹ * (baseDet C' E)⁻¹ =
      selfNorm C' E * baseDet C' E := by
    apply mul_left_cancel (a := O.lambda C')
    simpa only [mul_assoc] using hS
  have hb : ((omegaLine C).norm C' E)⁻¹ = selfNorm C' E * baseDet C' E ^ 2 := by
    calc
      _ = (((omegaLine C).norm C' E)⁻¹ * (baseDet C' E)⁻¹) * baseDet C' E := by
        rw [mul_assoc, inv_mul_cancel, mul_one]
      _ = (selfNorm C' E * baseDet C' E) * baseDet C' E := by rw [h]
      _ = selfNorm C' E * baseDet C' E ^ 2 := by rw [pow_two, mul_assoc]
  change baseDet C' E ^ 2 = (selfNorm C' E * (omegaLine C).norm C' E)⁻¹
  rw [mul_inv, hb]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

theorem lambda_up_squared (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (N : CurveLine C.toProjectiveFlatRelativeCurve) :
    (N.up C.toProjectiveFlatRelativeCurve E).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 * N.norm C.toProjectiveFlatRelativeCurve E ^ 2 *
        selfNorm C.toProjectiveFlatRelativeCurve E *
        ((omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹ := by
  rw [lambda_up]
  simp only [mul_pow]
  rw [horizontal_adjunction, mul_inv]
  apply Additive.ofMul.injective
  simp only [pow_two, ofMul_mul, ofMul_inv]
  abel

theorem lambda_down_squared (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (N : CurveLine C.toProjectiveFlatRelativeCurve) :
    (N.down C.toProjectiveFlatRelativeCurve E).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 * ((N.norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ 2 *
        selfNorm C.toProjectiveFlatRelativeCurve E *
        (omegaLine C).norm C.toProjectiveFlatRelativeCurve E := by
  rw [lambda_down]
  simp only [mul_pow, inv_pow]
  rw [horizontal_adjunction, inv_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul]
  abel

/-- Relative DRR for every positive horizontal twist, with arbitrary background `N`. -/
theorem relativeRR_up (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (N : CurveLine C.toProjectiveFlatRelativeCurve) (n : ℕ) :
    (N.upIter C.toProjectiveFlatRelativeCurve E n).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        (N.norm C.toProjectiveFlatRelativeCurve E ^ 2) ^ n *
        selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
        (((omegaLine C).norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ n := by
  induction n with
  | zero => simp [CurveLine.upIter]
  | succ n ih =>
    rw [CurveLine.upIter, lambda_up_squared, ih, norm_upIter,
      show (n+1)*(n+1) = n*n+(n+n)+1 by ring]
    simp only [mul_pow, pow_add, pow_succ, pow_zero, one_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel

/-- Relative DRR for every negative horizontal twist, with arbitrary background `N`. -/
theorem relativeRR_down (C : LCIProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) (N : CurveLine C.toProjectiveFlatRelativeCurve) (n : ℕ) :
    (N.downIter C.toProjectiveFlatRelativeCurve E n).lambda C.toProjectiveFlatRelativeCurve ^ 2 =
      N.lambda C.toProjectiveFlatRelativeCurve ^ 2 *
        (((N.norm C.toProjectiveFlatRelativeCurve E)⁻¹) ^ 2) ^ n *
        selfNorm C.toProjectiveFlatRelativeCurve E ^ (n*n) *
        (omegaLine C).norm C.toProjectiveFlatRelativeCurve E ^ n := by
  induction n with
  | zero => simp [CurveLine.downIter]
  | succ n ih =>
    rw [CurveLine.downIter, lambda_down_squared, ih, norm_downIter,
      mul_inv, ← inv_pow, inv_inv, show (n+1)*(n+1) = n*n+(n+n)+1 by ring]
    simp only [mul_pow, pow_add, pow_succ, pow_zero, one_mul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul]
    abel

end ArithCoh.DRR.HorizontalIteration

/-! Uncompiled compatibility facade: original imports and unmoved declarations retained;
original carrier declarations re-exported from OriginalOmegaCarriersCore. -/
