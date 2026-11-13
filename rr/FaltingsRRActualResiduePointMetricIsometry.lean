import FaltingsRRActualResiduePointGreenCore
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Actual point-core isometry used by the native complex Gram determinant.
The scalar includes SAME original J and ALL OTHER support Green factors.
The norm equality is proved from the genuine point core;no isometry premise.
Canonical tensor/SAME-e metric attachment is a separate explicit consumer. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))
local instance residueIsometryTopology : TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
variable (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))
  (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  (i : actualHorizontalResidueSupportIndex C E σ)

/-- Isometric coordinate on the TRUE original point fibre. Phase of J is
retained in the map;only its norm disappears from the proved norm formula. -/
def actualHorizontalResiduePointCoordinateIsometry :
    letI := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i
    letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
      InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    actualHorizontalResiduePointFibre C E σ i ≃ₗᵢ[ℂ] ℂ := by
  letI := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i
  letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let J := actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
    (actualHorizontalResidueJacobian C E k V hV hj ha)
  let G := actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i
  have hG : 0 < G := actualHorizontalResidueOtherGreenProduct_pos C E σ hSmooth P A hConnected i
  have hJ : J ≠ 0 := actualHorizontalResidueJacobian_point_ne_zero C E k V hV hj ha σ i
  let a : ℂ := (G : ℂ)/J
  have hane : a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hG)) hJ
  let c := (actualHorizontalResiduePointFibreCoordinate C E k V hV σ i).trans
    (LinearEquiv.smulOfNeZero ℂ ℂ a hane)
  refine {toLinearEquiv := c,norm_map' := ?_}
  intro v
  change ‖a * actualHorizontalResiduePointFibreCoordinate C E k V hV σ i v‖ = ‖v‖
  rw [actualHorizontalResiduePointGreenCore_norm]
  dsimp only [a]
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hG,norm_div]
  ring


/-- Exact whole fibre map,including complex phase of SAME J. -/
theorem actualHorizontalResiduePointCoordinateIsometry_apply
    (v : actualHorizontalResiduePointFibre C E σ i) :
    actualHorizontalResiduePointCoordinateIsometry C E σ hSmooth P A hConnected k V hV hj ha i v =
      (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
        (actualHorizontalResiduePointFibreCoordinate C E k V hV σ i v /
          actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
            (actualHorizontalResidueJacobian C E k V hV hj ha)) := by
  change _ * actualHorizontalResiduePointFibreCoordinate C E k V hV σ i v = _
  simp only [Units.val_mk0]
  ring

/-- Its value on literal native H0 is EXACT actual geometric residue point
value times OTHER-support product,not a selected scalar-model coordinate. -/
theorem actualHorizontalResiduePointCoordinateIsometry_native (w : actualHorizontalResidueH0 C E) :
    actualHorizontalResiduePointCoordinateIsometry C E σ hSmooth P A hConnected k V hV hj ha i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i
        (actualHorizontalResidueH0FrameSection C E k w)) =
      (actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
        actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w := by
  change _ * actualHorizontalResiduePointFibreCoordinate C E k V hV σ i _ = _
  simp only [Units.val_mk0]
  unfold actualHorizontalResidueH0PointValue
  ring


/-- Literal native H0 point Gram entry under the SAME original Hermitian
core. This is the finite supported-term determinant receiver,not generic
H0/H1 substituted for the whole curve complex. -/
theorem actualHorizontalResiduePointGreenCore_native_inner
    (w₁ w₂ : actualHorizontalResidueH0 C E) :
    (actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i).inner
      (actualHorizontalResidueLocalPointSection C E k V hV σ i
        (actualHorizontalResidueH0FrameSection C E k w₁))
      (actualHorizontalResidueLocalPointSection C E k V hV σ i
        (actualHorizontalResidueH0FrameSection C E k w₂)) =
    inner ℂ
      ((actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
        actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w₁)
      ((actualHorizontalResidueOtherGreenProduct C E σ hSmooth P A hConnected i : ℂ) *
        actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w₂) := by
  let core := actualHorizontalResiduePointGreenCore C E σ hSmooth P A hConnected k V hV hj ha i
  letI := core
  letI : NormedAddCommGroup (actualHorizontalResiduePointFibre C E σ i) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ (actualHorizontalResiduePointFibre C E σ i) :=
    InnerProductSpace.ofCore core.toCore
  have h := (actualHorizontalResiduePointCoordinateIsometry C E σ hSmooth P A hConnected k V hV hj ha i).inner_map_map
    (actualHorizontalResidueLocalPointSection C E k V hV σ i
      (actualHorizontalResidueH0FrameSection C E k w₁))
    (actualHorizontalResidueLocalPointSection C E k V hV σ i
      (actualHorizontalResidueH0FrameSection C E k w₂))
  rw [actualHorizontalResiduePointCoordinateIsometry_native,
    actualHorizontalResiduePointCoordinateIsometry_native] at h
  exact h.symm

end ArithCoh.Faltings.RiemannRochConstruction
