import RequestProject.SerreLambda.ArithmeticSerreTargetNaturality
import RequestProject.SerreLambda.SheafTensorSectionCore
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
import RequestProject.Reuse.AnthropicModuleFrames

/-! Private endpoint fragment. SOURCE ONLY / UNCOMPILED.
The original inverse-ideal Serre arrow and the original insertion-kernel
inclusion agree on evaluation-coherent ORIGINAL section representatives.
No arbitrary sheaf isomorphism, trace premise, cone homotopy, Ext comparison,
finite-support duality, or determinant metric is supplied as a hypothesis.
This file does not claim a compiled global contraction-square theorem. -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct

namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The actual structure module is a line bundle, via its original restriction
and pullback-unit isomorphisms. No chosen frame is identified with one. -/
private theorem originalUnit_locallyRankOne (X : Scheme.{0}) :
    LocallyRankOne (SheafOfModules.unit X.ringCatSheaf) := by
  intro x
  refine ⟨⊤, by trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : X.Opens).ι

private def originalInverseCoordinate {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (k : X) (W : X.Opens)
    (hW : W ≤ lineInverseCover L hL k) :
    Γ(lineInverse L hL, W) ≃ₗ[Γ(X, W)] Γ(X, W) :=
  chartSections (inverseLineFrameCocycle (lineInverseCover L hL)
    (lineInverseOriginalCoordinates L hL)) k hW

private def originalLineGenerator {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (k : X) (W : X.Opens)
    (hW : W ≤ lineInverseCover L hL k) : Γ(L, W) :=
  ((lineInverseOriginalCoordinates L hL k).e W hW).symm 1

private def originalInverseGenerator {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (k : X) (W : X.Opens)
    (hW : W ≤ lineInverseCover L hL k) : Γ(lineInverse L hL, W) :=
  (originalInverseCoordinate L hL k W hW).symm 1

private theorem originalInverseGenerator_pairing {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (k : X) (W : X.Opens)
    (hW : W ≤ lineInverseCover L hL k) :
    (lineInverseSectionPairing L hL).app W
      (originalLineGenerator L hL k W hW)
      (originalInverseGenerator L hL k W hW) = 1 := by
  rw [lineInverseSectionPairing_coordinates L hL k W hW]
  change (lineInverseOriginalCoordinates L hL k).e W hW
      (((lineInverseOriginalCoordinates L hL k).e W hW).symm 1) *
    originalInverseCoordinate L hL k W hW
      ((originalInverseCoordinate L hL k W hW).symm 1) = 1
  simp only [LinearEquiv.apply_symm_apply, mul_one]

/-- Evaluation-normalized actual inverse-unit section. The original chosen
unit frame need not itself be the section 1. Its scalar is retained here. -/
private def originalUnitInverseOne {X : Scheme.{0}} (j : X) (W : X.Opens)
    (hW : W ≤ lineInverseCover (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X) j) :
    Γ(lineInverse (SheafOfModules.unit X.ringCatSheaf) (originalUnit_locallyRankOne X), W) :=
  (originalInverseCoordinate (SheafOfModules.unit X.ringCatSheaf)
    (originalUnit_locallyRankOne X) j W hW).symm
      (show Γ(X, W) from originalLineGenerator (SheafOfModules.unit X.ringCatSheaf)
        (originalUnit_locallyRankOne X) j W hW)

private theorem originalUnitInverseOne_pairing {X : Scheme.{0}} (j : X)
    (W : X.Opens)
    (hW : W ≤ lineInverseCover (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X) j) :
    (lineInverseSectionPairing (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X)).app W (Scheme.Modules.unitSection W)
        (originalUnitInverseOne j W hW) = 1 := by
  let e := (lineInverseOriginalCoordinates (SheafOfModules.unit X.ringCatSheaf)
    (originalUnit_locallyRankOne X) j).e W hW
  let r : Γ(X, W) := e.symm 1
  have hr : r • Scheme.Modules.unitSection W = e.symm 1 :=
    Scheme.Modules.smul_unitSection r
  rw [lineInverseSectionPairing_coordinates _ _ j W hW]
  change e (Scheme.Modules.unitSection W) *
    originalInverseCoordinate (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X) j W hW
      ((originalInverseCoordinate (SheafOfModules.unit X.ringCatSheaf)
        (originalUnit_locallyRankOne X) j W hW).symm r) = 1
  rw [LinearEquiv.apply_symm_apply, mul_comm]
  calc
    r * e (Scheme.Modules.unitSection W) =
        e (r • Scheme.Modules.unitSection W) := by
      rw [map_smul, smul_eq_mul]
    _ = 1 := by rw [hr, LinearEquiv.apply_symm_apply]

/-- Exact section value of the actual contravariant inverse-ideal map.
The local equation is the image of the ORIGINAL ideal frame generator. -/
private theorem inverseIdealMap_unitInverseOne {X D : Scheme.{0}} (ι : D ⟶ X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) (k j : X) (W : X.Opens)
    (hI_W : W ≤ lineInverseCover (immersionIdealSheaf ι) hI k)
    (hO_W : W ≤ lineInverseCover (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X) j) :
    (lineInverseMap hI (originalUnit_locallyRankOne X) (immersionIdealInclusion ι)).app W
      (originalUnitInverseOne j W hO_W) =
    (show Γ(X, W) from (immersionIdealInclusion ι).app W
      (originalLineGenerator (immersionIdealSheaf ι) hI k W hI_W)) •
        originalInverseGenerator (immersionIdealSheaf ι) hI k W hI_W := by
  let a := originalLineGenerator (immersionIdealSheaf ι) hI k W hI_W
  let r : Γ(X, W) := (immersionIdealInclusion ι).app W a
  let u := originalUnitInverseOne j W hO_W
  have h := lineInverseMap_evaluation hI (originalUnit_locallyRankOne X)
    (immersionIdealInclusion ι) W a u
  rw [lineInverseSectionPairing_coordinates _ _ k W hI_W] at h
  have hr : (lineInverseSectionPairing (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X)).app W r u = r := by
    calc
      _ = (lineInverseSectionPairing (SheafOfModules.unit X.ringCatSheaf)
          (originalUnit_locallyRankOne X)).app W (r • Scheme.Modules.unitSection W) u := by
            rw [Scheme.Modules.smul_unitSection]
      _ = r * (lineInverseSectionPairing (SheafOfModules.unit X.ringCatSheaf)
          (originalUnit_locallyRankOne X)).app W (Scheme.Modules.unitSection W) u := by
            rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      _ = r := by rw [originalUnitInverseOne_pairing j W hO_W, mul_one]
  apply (originalInverseCoordinate (immersionIdealSheaf ι) hI k W hI_W).injective
  simp only [map_smul, originalInverseGenerator, LinearEquiv.apply_symm_apply,
    smul_eq_mul, mul_one]
  change originalInverseCoordinate (immersionIdealSheaf ι) hI k W hI_W
    ((lineInverseMap hI (originalUnit_locallyRankOne X) (immersionIdealInclusion ι)).app W u) = r
  simpa only [a, originalLineGenerator, LinearEquiv.apply_symm_apply, one_mul]
    using h.trans hr

/-- The literal S6 target map and the literal Cartier insertion inclusion
on the same evaluation-normalized local representatives. This retains all
sheafification units and both actual sheaf morphisms in the statement. -/
private theorem arithmeticSerreTargetMap_ideal_section
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) (k j : C.X) (W : C.X.Opens)
    (hI_W : W ≤ lineInverseCover (immersionIdealSheaf ι) hI k)
    (hO_W : W ≤ lineInverseCover (SheafOfModules.unit C.X.ringCatSheaf)
      (originalUnit_locallyRankOne C.X) j) (z : Γ(omegaAdj C, W)) :
    (arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
      (immersionIdealInclusion ι)).app W
        (sheafTensorSection (omegaAdj C)
          (lineInverse (SheafOfModules.unit C.X.ringCatSheaf) (originalUnit_locallyRankOne C.X)) W
          (z ⊗ₜ[Γ(C.X, W)] originalUnitInverseOne j W hO_W)) =
    (((twistDownIdealTensorIso ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)
        (arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf ι) hI)).hom ≫
      kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (arithmeticSerreTarget C (immersionIdealSheaf ι) hI))).app W)
      (sheafTensorSection (immersionIdealSheaf ι)
        (arithmeticSerreTarget C (immersionIdealSheaf ι) hI) W
        (originalLineGenerator (immersionIdealSheaf ι) hI k W hI_W ⊗ₜ[Γ(C.X, W)]
          sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf ι) hI) W
            (z ⊗ₜ[Γ(C.X, W)]
              originalInverseGenerator (immersionIdealSheaf ι) hI k W hI_W))) := by
  let a := originalLineGenerator (immersionIdealSheaf ι) hI k W hI_W
  let u := originalUnitInverseOne j W hO_W
  let v := originalInverseGenerator (immersionIdealSheaf ι) hI k W hI_W
  let r : Γ(C.X, W) := (immersionIdealInclusion ι).app W a
  let b := sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf ι) hI) W
    (z ⊗ₜ[Γ(C.X, W)] v)
  have hMap := sheafTensorSection_map (X := C.X)
    (F := omegaAdj C) (F' := omegaAdj C)
    (G := lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
      (originalUnit_locallyRankOne C.X))
    (G' := lineInverse (immersionIdealSheaf ι) hI)
    (𝟙 (omegaAdj C))
    (lineInverseMap hI (originalUnit_locallyRankOne C.X) (immersionIdealInclusion ι))
    W z u
  have hMul := twistDownIdealTensorIso_section_mul ι
    (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)
    (arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf ι) hI) W a b
  have hScalar :
      (lineInverseMap hI (originalUnit_locallyRankOne C.X)
        (immersionIdealInclusion ι)).app W u = r • v :=
    inverseIdealMap_unitInverseOne ι hI k j W hI_W hO_W
  have hTensor :
      sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf ι) hI) W
        (z ⊗ₜ[Γ(C.X, W)]
          (lineInverseMap hI (originalUnit_locallyRankOne C.X)
            (immersionIdealInclusion ι)).app W u) = r • b := by
    rw [hScalar, TensorProduct.tmul_smul, map_smul]
  exact hMap.trans (hTensor.trans hMul.symm)

end ArithCoh.Faltings.RiemannRochConstruction
