module

public import RequestProject.DRR.Divisor.TwistTensor
public import RequestProject.DRR.Divisor.NormLineProjective
public import RequestProject.ProjectiveFiniteness.ArithmeticCurve

/-!
# CUBE-H5: the horizontal-divisor cross-effect on a projective flat curve

Let `C` be a projective flat relative curve over `S = Spec 𝓞_K`, `D ⊂ C.X` an effective relative
Cartier divisor finite flat over `S`, and `N` a line bundle on `C.X`. All finiteness hypotheses of
CUBE-H2/H3 are discharged by the existing finiteness theorem `arithmeticCurve_Hq_finite`, because
every module involved is a line bundle. `N(-D)` is a line bundle by CUBE-H4.

* `curveLambda C L hL = Det H⁰(C.X, L) · (Det H¹(C.X, L))⁻¹ ∈ Pic 𝓞_K` for a line bundle `L`, and
  `curveLambda_congr`: it only depends on `L` up to isomorphism.
* `crossB C L M = λ(L ⊗ M) · λ(𝒪) · λ(L)⁻¹ · λ(M)⁻¹`, the cross-effect of `λ` on line bundles, with
  the actual sheaf tensor product.
* `curveNormLine C E N = N_{D/S}(N|_D) = Det H⁰(D, N|_D) · (Det H⁰(D, 𝒪_D))⁻¹`.
* **`crossB_twistDownUnit` (horizontal CUBE, negative sign).** `B(𝒪(-D), N) = N_{D/S}(N|_D)⁻¹` in
  `Pic 𝓞_K`, with no finiteness hypothesis.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Line bundles on a projective flat curve have finite cohomology. -/
theorem curve_HR_finite (L : C.X.Modules) (hL : LocallyRankOne L) (q : ℕ) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) L q) :=
  ArithCoh.ProjectiveFiniteness.arithmeticCurve_Hq_finite C L
    (ArithCoh.SerreLambda.localFrames_of_locallyRankOne L hL) q

/-- **The λ-class of a line bundle on the curve**: `Det H⁰ · (Det H¹)⁻¹ ∈ Pic 𝓞_K`. -/
def curveLambda (L : C.X.Modules) (hL : LocallyRankOne L) : CommRing.Pic (𝓞 K) :=
  haveI := curve_HR_finite C L hL 0
  haveI := curve_HR_finite C L hL 1
  lambdaClass K C.f L

/-- The λ-class only depends on the line bundle up to isomorphism. -/
theorem curveLambda_congr {L L' : C.X.Modules} (e : L ≅ L') (hL : LocallyRankOne L)
    (hL' : LocallyRankOne L') : curveLambda C L hL = curveLambda C L' hL' := by
  haveI := curve_HR_finite C L hL 0
  haveI := curve_HR_finite C L hL 1
  haveI := curve_HR_finite C L' hL' 0
  haveI := curve_HR_finite C L' hL' 1
  change sheafLambdaClass K (baseAction (baseHom C.f) L) ⊤ =
    sheafLambdaClass K (baseAction (baseHom C.f) L') ⊤
  unfold sheafLambdaClass
  rw [modDet_congr K (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f) e 0),
    modDet_congr K (ArithCoh.PNCoh.HR_linearEquiv_of_iso (baseHom C.f) e 1)]

/-- **The cross-effect of `λ` on line bundles**:
`B(L, M) = λ(L ⊗ M) · λ(𝒪) · λ(L)⁻¹ · λ(M)⁻¹ ∈ Pic 𝓞_K`. -/
def crossB (L M : C.X.Modules) (hL : LocallyRankOne L) (hM : LocallyRankOne M) :
    CommRing.Pic (𝓞 K) :=
  curveLambda C (sheafTensor L M) (sheafTensor_locallyRankOne L M hL hM) *
    curveLambda C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X) *
    (curveLambda C L hL)⁻¹ * (curveLambda C M hM)⁻¹

variable (E : RelEffCartierDivisor C.f)

/-- `H⁰(D, N|_D)` is finite for a line bundle `N`. -/
theorem curve_restrict_H0_finite (N : C.X.Modules) (hN : LocallyRankOne N) :
    Module.Finite (𝓞 K) (HR (baseHom (E.ι ≫ C.f)) ((Scheme.Modules.pullback E.ι).obj N) 0) := by
  haveI := curve_HR_finite C N hN 0
  haveI := curve_HR_finite C _ (locallyRankOne_twistDown E.ι N E.cartier hN) 1
  exact finite_restrict_H0 E N hN

/-- `H⁰(D, 𝒪_D)` is finite. -/
theorem curve_unit_H0_finite :
    Module.Finite (𝓞 K)
      (HR (baseHom (E.ι ≫ C.f)) (SheafOfModules.unit E.D.ringCatSheaf) 0) := by
  haveI := curve_HR_finite C _ (locallyRankOne_unit C.X) 0
  haveI := curve_HR_finite C _ (locallyRankOne_twistDownUnit E) 1
  exact finite_unit_H0 E

/-- **The finite-flat norm line** `N_{D/S}(N|_D) = Det H⁰(D, N|_D) · (Det H⁰(D, 𝒪_D))⁻¹`. -/
def curveNormLine (N : C.X.Modules) (hN : LocallyRankOne N) : CommRing.Pic (𝓞 K) :=
  haveI := curve_restrict_H0_finite C E N hN
  haveI := curve_unit_H0_finite C E
  normLineClass K E ((Scheme.Modules.pullback E.ι).obj N)

/-- **CUBE-H5. Horizontal CUBE, negative sign.** For an effective relative Cartier divisor `D`
finite flat over `Spec 𝓞_K` and a line bundle `N`,

`B(𝒪(-D), N) = λ(𝒪(-D) ⊗ N) · λ(𝒪) · λ(𝒪(-D))⁻¹ · λ(N)⁻¹ = N_{D/S}(N|_D)⁻¹` in `Pic 𝓞_K`. -/
theorem crossB_twistDownUnit (N : C.X.Modules) (hN : LocallyRankOne N) :
    crossB C (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)) N
      (locallyRankOne_twistDownUnit E) hN = (curveNormLine C E N hN)⁻¹ := by
  have hND := locallyRankOne_twistDown E.ι N E.cartier hN
  have hOD := locallyRankOne_twistDownUnit E
  have hO := locallyRankOne_unit C.X
  haveI := curve_HR_finite C N hN 0
  haveI := curve_HR_finite C N hN 1
  haveI := curve_HR_finite C _ hND 0
  haveI := curve_HR_finite C _ hND 1
  haveI := curve_HR_finite C _ hO 0
  haveI := curve_HR_finite C _ hO 1
  haveI := curve_HR_finite C _ hOD 0
  haveI := curve_HR_finite C _ hOD 1
  have h := crossEffect_eq_normLine K E N hN
  rw [crossB, curveLambda_congr C (twistDownTensorIso E.ι N hN) _ hND]
  refine Eq.trans ?_ h
  change lambdaClass K C.f (twistDown E.ι N) * lambdaClass K C.f _ *
      (lambdaClass K C.f (twistDown E.ι (SheafOfModules.unit C.X.ringCatSheaf)))⁻¹ *
      (lambdaClass K C.f N)⁻¹ = _
  unfold crossEffect
  rw [mul_right_comm (lambdaClass K C.f (twistDown E.ι N)), mul_right_comm _ (lambdaClass K C.f _),
    mul_right_comm (lambdaClass K C.f (twistDown E.ι N))]

end ArithCoh.DRR.Divisor
