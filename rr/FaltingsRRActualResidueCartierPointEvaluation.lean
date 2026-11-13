import FaltingsRRActualResidueComplexTensor
import RequestProject.RelativeCanonical.GeometricComplexPointFunctional

/-! Canonical inverse-Cartier evaluation on the TRUE point tensor fibre.
Immediate metric consumer: the inverse factor of native omegaAdj(E)|E,
paired with the SAME original Cartier generator has value ONE after actual
pullback/tensor/unit maps. This is not evaluation of the vanishing function t. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Geom
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueCartierPoint
private theorem pointIso_cancel {R : Type} [Ring R] {M N : ModuleCat R}
    (e : M ≅ N) (v : M) : e.inv (e.hom v) = v :=
  ConcreteCategory.congr_hom e.hom_inv_id v

private theorem inverseEvaluation_section {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (W : X.Opens) (x : Γ(L,W)) (y : Γ(lineInverse L hL,W)) :
    (lineInverseEvaluation L hL).hom.app W
      (sheafTensorSection L (lineInverse L hL) W (x ⊗ₜ[Γ(X,W)] y)) =
      (lineInverseSectionPairing L hL).app W x y := by
  let U := lineInverseCover L hL
  let A := lineInverseOriginalCoordinates L hL
  let hU := lineInverseCover_covers L hL
  change (chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W
    ((chartTensorIso (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm) hU).hom.app W
      ((sheafTensorMap (lineFrameIso U A hU).inv (𝟙 (lineInverseOfFrames U A))).app W
        (sheafTensorSection L (lineInverseOfFrames U A) W (x ⊗ₜ[Γ(X, W)] y)))) = _
  rw [sheafTensorSection_map]
  exact congrArg (fun s : ChartSec U (chartCocycleOne U) W =>
    (chartOneIso U (chartCocycleOne U) (fun _ _ => rfl) hU).hom.app W s)
      (chartTensorIso_section (g := lineFrameCocycle U A)
        (g' := inverseLineFrameCocycle U A) (g'' := chartCocycleOne U)
        (fun i j => (lineFrameCocycle_inverse_transition U A i j).symm) hU W
        ((lineFrameIso U A hU).inv.app W x) y)

end ResidueCartierPoint
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

private def actualCartierIdealCoordinates (k : actualResidueFrameIndex C) :
    ModuleTrivialOn (immersionIdealSheaf E.ι) (actualResidueFrameOpen C E k) :=
  (lineInverseOriginalCoordinates (immersionIdealSheaf E.ι) E.cartier k.2.2).mono inf_le_right

/-- Actual arithmetic point tensor comparison for the original Cartier ideal
and its inverse,constructed from the original frames and adjunction. -/
def actualHorizontalCartierPointTensorSheafIso :=
  originalTensorPullbackIso (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
    (actualResidueFrameOpen C E) (actualCartierIdealCoordinates C E)
    (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E)

/-- TRUE point tensor evaluation: inverse tensor pullback,actual original
lineInverseEvaluation,and original point/global-unit comparison. -/
def actualHorizontalCartierPointTensorEvaluation :=
  (geometricComplexPointFunctional
    (sheafTensor (immersionIdealSheaf E.ι) (lineInverse (immersionIdealSheaf E.ι) E.cartier))
    (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
    (lineInverseEvaluation (immersionIdealSheaf E.ι) E.cartier).hom).comp
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualHorizontalCartierPointTensorSheafIso C E σ i)).symm.toLinearEquiv.toLinearMap)

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

/-- Same actual inverse-Cartier point tensor vector,from the original
Cartier generator and its original normalized inverse before pullback. -/
def actualHorizontalCartierPointTensorRaw := by
  let U := actualResidueFrameOpen C E k
  let f := actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι
  letI : Nonempty (E.ι ⁻¹ᵁ U) := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  have hr : Set.range f ⊆ (U : Set C.X) := by
    rintro _ ⟨x,rfl⟩
    exact actualHorizontalResidueDivisorPoint_range_open C E σ i (E.ι ⁻¹ᵁ U) ⟨x,rfl⟩
  exact ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (actualHorizontalCartierPointTensorSheafIso C E σ i)).hom
    (geometricComplexPointSection
      (sheafTensor (immersionIdealSheaf E.ι) (lineInverse (immersionIdealSheaf E.ι) E.cartier))
      f U hr (sheafTensorSection _ _ U
        (actualResidueCartierGenerator C E k U le_rfl ⊗ₜ[Γ(C.X,U)]
          (((actualResidueInverseCoordinates C E k).e U le_rfl).symm 1))))

/-- Actual point inverse pairing is ONE under SAME original evaluation map.
No residue/inverse-frame value,point tensor normalization or metric is input. -/
theorem actualHorizontalCartierPointTensorEvaluation_raw :
    actualHorizontalCartierPointTensorEvaluation C E σ i
      (actualHorizontalCartierPointTensorRaw C E σ i k V hV) = 1 := by
  unfold actualHorizontalCartierPointTensorEvaluation actualHorizontalCartierPointTensorRaw
  dsimp only
  rw [LinearMap.comp_apply]
  change geometricComplexPointFunctional _ _ _
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualHorizontalCartierPointTensorSheafIso C E σ i)).inv
      (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
        (actualHorizontalCartierPointTensorSheafIso C E σ i)).hom _)) = 1
  rw [ResidueCartierPoint.pointIso_cancel]
  rw [geometricComplexPointFunctional_section,ResidueCartierPoint.inverseEvaluation_section,
    actualResidueCartierGenerator_inverse_pairing,map_one,map_one]
end ArithCoh.Faltings.RiemannRochConstruction
