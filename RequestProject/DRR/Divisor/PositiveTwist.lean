module

public import RequestProject.DRR.Divisor.CurveCrossEffect
public import RequestProject.RelativeCanonical.LineRepresentation
public import RequestProject.DRR.Divisor.AffineCommonFramesCore
public import RequestProject.DRR.Divisor.PositiveTwistCocycleCore
public import RequestProject.DRR.Divisor.PositiveTwistCommonFramesCore

/-!
# CUBE-H6 (a): the positive twist `N(D)` and its insertion formula

Let `D` be an effective relative Cartier divisor finite flat over `S = Spec 𝓞_K` on a projective
flat curve, with ideal sheaf `I = 𝒪(-D)`, and let `N` be a line bundle. On a common trivialising
cover of `N` and `I`, with transition cocycles `n` and `h`:

* `ChartCocycle.inv`: the inverse cocycle `h⁻¹_{ij} = h_{ji}`. `twistUpUnit = 𝒪(D)` is the chart
  line bundle of `h⁻¹`, and `twistUp = N(D)` that of `h⁻¹ · n`.
* `twistUpTensorIso`: `𝒪(D) ⊗ N ≅ N(D)`.
* `twistDown_twistUp_iso`: `N(D)(-D) ≅ N`.
* `twistDown_twistUpUnit_iso`: `𝒪(D)(-D) ≅ 𝒪`.
* **`curveLambda_twistUp` (positive insertion).** `λ(N(D)) = λ(N) · Det H⁰(D, N(D)|_D)`.
* **`crossB_twistUpUnit` (horizontal CUBE, positive sign, norm form).**
  `B(𝒪(D), N) = N_{D/S}(N(D)|_D) · N_{D/S}(𝒪(D)|_D)⁻¹`.

Turning the right-hand side into `N_{D/S}(N|_D)` needs two more inputs: pullback to `D` commutes
with the tensor product, and the norm is multiplicative on `D`. Both are proved in
`NormLineTensor`, which gives `B(𝒪(D), N) = N_{D/S}(N|_D)` (`crossB_twistUpUnit_eq_normLine`).
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace NumberField
open ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.DRR.Divisor

section Cocycles

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens}

end Cocycles

section Frames

variable {X : Scheme.{0}}

end Frames

section Twist

variable {X : Scheme.{0}} {F G : X.Modules} (c : CommonFrames F G)

end Twist

section Curve

variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)

/-- The common trivialising cover of `N` and `I_D`. -/
def divisorFrames : CommonFrames N (immersionIdealSheaf E.ι) :=
  commonFrames N _ hN E.cartier

/-- **`𝒪(D)`**, the inverse of the ideal sheaf, on the common cover of `N` and `I_D`. -/
abbrev twistUpUnit : C.X.Modules := (divisorFrames C E N hN).invG

/-- **`N(D)`**, on the common cover of `N` and `I_D`. -/
abbrev twistUp : C.X.Modules := (divisorFrames C E N hN).invGF

lemma twistUpUnit_locallyRankOne : LocallyRankOne (twistUpUnit C E N hN) :=
  (divisorFrames C E N hN).invG_locallyRankOne

lemma twistUp_locallyRankOne : LocallyRankOne (twistUp C E N hN) :=
  (divisorFrames C E N hN).invGF_locallyRankOne

/-- `𝒪(D) ⊗ N ≅ N(D)`. -/
def twistUpTensorIso : sheafTensor (twistUpUnit C E N hN) N ≅ twistUp C E N hN :=
  (divisorFrames C E N hN).invGTensorIso

/-- **`N(D)(-D) ≅ N`.** -/
def twistDown_twistUp_iso : twistDown E.ι (twistUp C E N hN) ≅ N :=
  (twistDownIdealTensorIso E.ι _ (twistUp_locallyRankOne C E N hN)).symm ≪≫
    (divisorFrames C E N hN).tensorInvGFIso

/-- **`𝒪(D)(-D) ≅ 𝒪`.** -/
def twistDown_twistUpUnit_iso :
    twistDown E.ι (twistUpUnit C E N hN) ≅ SheafOfModules.unit C.X.ringCatSheaf :=
  (twistDownIdealTensorIso E.ι _ (twistUpUnit_locallyRankOne C E N hN)).symm ≪≫
    (divisorFrames C E N hN).tensorInvGIso

/-- **Positive insertion.** `λ(N(D)) = λ(N) · Det H⁰(D, N(D)|_D)`. -/
theorem curveLambda_twistUp :
    haveI := curve_restrict_H0_finite C E _ (twistUp_locallyRankOne C E N hN)
    curveLambda C (twistUp C E N hN) (twistUp_locallyRankOne C E N hN) =
      curveLambda C N hN *
        modDet K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (twistUp C E N hN)) 0) := by
  have hM := twistUp_locallyRankOne C E N hN
  have hMD := locallyRankOne_twistDown E.ι _ E.cartier hM
  haveI := curve_HR_finite C _ hM 0
  haveI := curve_HR_finite C _ hM 1
  haveI := curve_HR_finite C _ hMD 0
  haveI := curve_HR_finite C _ hMD 1
  have h := lambdaClass_insertion K E _ hM
  rw [← curveLambda_congr C (twistDown_twistUp_iso C E N hN) hMD hN]
  exact h

/-- The same for `𝒪(D)`: `λ(𝒪(D)) = λ(𝒪) · Det H⁰(D, 𝒪(D)|_D)`. -/
theorem curveLambda_twistUpUnit :
    haveI := curve_restrict_H0_finite C E _ (twistUpUnit_locallyRankOne C E N hN)
    curveLambda C (twistUpUnit C E N hN) (twistUpUnit_locallyRankOne C E N hN) =
      curveLambda C (SheafOfModules.unit C.X.ringCatSheaf) (locallyRankOne_unit C.X) *
        modDet K (HR (baseHom (E.ι ≫ C.f))
          ((Scheme.Modules.pullback E.ι).obj (twistUpUnit C E N hN)) 0) := by
  have hM := twistUpUnit_locallyRankOne C E N hN
  have hMD := locallyRankOne_twistDown E.ι _ E.cartier hM
  haveI := curve_HR_finite C _ hM 0
  haveI := curve_HR_finite C _ hM 1
  haveI := curve_HR_finite C _ hMD 0
  haveI := curve_HR_finite C _ hMD 1
  have h := lambdaClass_insertion K E _ hM
  rw [← curveLambda_congr C (twistDown_twistUpUnit_iso C E N hN) hMD (locallyRankOne_unit C.X)]
  exact h

lemma cross_aux_pos {G : Type*} [CommGroup G] (n o a b c : G) :
    n * a * o * (o * b)⁻¹ * n⁻¹ = (a * c⁻¹) * (b * c⁻¹)⁻¹ := by
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

/-- **CUBE-H6 (a). Horizontal CUBE, positive sign, norm form.**
`B(𝒪(D), N) = N_{D/S}(N(D)|_D) · N_{D/S}(𝒪(D)|_D)⁻¹` in `Pic 𝓞_K`. -/
theorem crossB_twistUpUnit :
    crossB C (twistUpUnit C E N hN) N (twistUpUnit_locallyRankOne C E N hN) hN =
      curveNormLine C E (twistUp C E N hN) (twistUp_locallyRankOne C E N hN) *
        (curveNormLine C E (twistUpUnit C E N hN) (twistUpUnit_locallyRankOne C E N hN))⁻¹ := by
  rw [crossB, curveLambda_congr C (twistUpTensorIso C E N hN) _
    (twistUp_locallyRankOne C E N hN), curveLambda_twistUp, curveLambda_twistUpUnit]
  unfold curveNormLine normLineClass
  exact cross_aux_pos _ _ _ _ _

end Curve

end ArithCoh.DRR.Divisor
