import RequestProject.SerreLambda.ArithmeticSerreTargetNaturality
import RequestProject.SerreLambda.SheafTensorSectionCore
import RequestProject.DRR.Divisor.TwistTensorSectionNormalization
import RequestProject.Reuse.AnthropicModuleFrames
import Lean.Util.CollectAxioms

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

/-- Evaluation at the actual unit section is the coefficient of the already
normalized inverse-unit generator, on its original frame open. -/
private theorem originalUnitInverseOne_spans {X : Scheme.{0}} (j : X)
    (W : X.Opens)
    (hW : W ≤ lineInverseCover (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X) j)
    (y : Γ(lineInverse (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X), W)) :
    y = (lineInverseSectionPairing (SheafOfModules.unit X.ringCatSheaf)
      (originalUnit_locallyRankOne X)).app W (Scheme.Modules.unitSection W) y •
        originalUnitInverseOne j W hW := by
  let c := originalInverseCoordinate (SheafOfModules.unit X.ringCatSheaf)
    (originalUnit_locallyRankOne X) j W hW
  let e := (lineInverseOriginalCoordinates (SheafOfModules.unit X.ringCatSheaf)
    (originalUnit_locallyRankOne X) j).e W hW
  let u := originalUnitInverseOne j W hW
  have hu := originalUnitInverseOne_pairing j W hW
  rw [lineInverseSectionPairing_coordinates _ _ j W hW] at hu
  change e (Scheme.Modules.unitSection W) * c u = 1 at hu
  apply c.injective
  rw [map_smul, smul_eq_mul, lineInverseSectionPairing_coordinates _ _ j W hW]
  change c y = (e (Scheme.Modules.unitSection W) * c y) * c u
  calc
    c y = 1 * c y := (one_mul _).symm
    _ = (e (Scheme.Modules.unitSection W) * c u) * c y := by rw [hu]
    _ = (e (Scheme.Modules.unitSection W) * c y) * c u := by ring

/-- On each original ideal/unit frame overlap, the actual restriction unit
kills the actual S6 inverse-ideal arrow on every original pure section tensor. -/
private theorem arithmeticSerreTargetMap_ideal_unit_local
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) (k j : C.X) (W : C.X.Opens)
    (hI_W : W ≤ lineInverseCover (immersionIdealSheaf ι) hI k)
    (hO_W : W ≤ lineInverseCover (SheafOfModules.unit C.X.ringCatSheaf)
      (originalUnit_locallyRankOne C.X) j)
    (z : Γ(omegaAdj C, W))
    (y : Γ(lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
      (originalUnit_locallyRankOne C.X), W)) :
    ((arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
      (immersionIdealInclusion ι) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
          (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)).app W)
      (sheafTensorSection (omegaAdj C)
        (lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
          (originalUnit_locallyRankOne C.X)) W (z ⊗ₜ[Γ(C.X, W)] y)) = 0 := by
  let S := arithmeticSerreTarget C (immersionIdealSheaf ι) hI
  let q := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app S
  let f := arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
    (immersionIdealInclusion ι)
  let a := originalLineGenerator (immersionIdealSheaf ι) hI k W hI_W
  let v := originalInverseGenerator (immersionIdealSheaf ι) hI k W hI_W
  let b := sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf ι) hI) W
    (z ⊗ₜ[Γ(C.X, W)] v)
  let t := sheafTensorSection (immersionIdealSheaf ι) S W
    (a ⊗ₜ[Γ(C.X, W)] b)
  let e := twistDownIdealTensorIso ι S
    (arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf ι) hI)
  have hgen := arithmeticSerreTargetMap_ideal_section C ι hI k j W hI_W hO_W z
  have hzero := congrArg (fun m : kernel q ⟶ _ => m.app W (e.hom.app W t))
    (kernel.condition q)
  have hlocal : (f ≫ q).app W
      (sheafTensorSection (omegaAdj C)
        (lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
          (originalUnit_locallyRankOne C.X)) W
          (z ⊗ₜ[Γ(C.X, W)] originalUnitInverseOne j W hO_W)) = 0 :=
    (congrArg (fun s : Γ(S, W) => q.app W s) hgen).trans hzero
  rw [originalUnitInverseOne_spans j W hO_W y,
    TensorProduct.tmul_smul, map_smul, Scheme.Modules.Hom.app_smul, hlocal, smul_zero]

/-- The original geometric Serre arrow has zero composite with the literal
restriction unit. Sheaf descent is used only to compare these existing maps. -/
theorem arithmeticSerreTargetMap_ideal_comp_restriction_zero
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) :
    arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
      (immersionIdealInclusion ι) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
          (arithmeticSerreTarget C (immersionIdealSheaf ι) hI) = 0 := by
  let U : C.X → C.X.Opens := fun x =>
    lineInverseCover (immersionIdealSheaf ι) hI x ⊓
      lineInverseCover (SheafOfModules.unit C.X.ringCatSheaf)
        (originalUnit_locallyRankOne C.X) x
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨x, (hI x).choose_spec.1, (originalUnit_locallyRankOne C.X x).choose_spec.1⟩
  let L := omegaAdj C
  let J := lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
    (originalUnit_locallyRankOne C.X)
  let S := arithmeticSerreTarget C (immersionIdealSheaf ι) hI
  let Q := (Scheme.Modules.pushforward ι).obj ((Scheme.Modules.pullback ι).obj S)
  let g : sheafTensor L J ⟶ Q :=
    arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
      (immersionIdealInclusion ι) ≫
        (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app S
  change g = 0
  apply sheafTensorSection_hom_ext
  intro W z y
  change g.app W (sheafTensorSection L J W (z ⊗ₜ[Γ(C.X, W)] y)) = 0
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨Q.presheaf, Q.isSheaf⟩
    (fun x => W ⊓ U x) W (fun _ => homOfLE inf_le_left) ?_ _ _ (fun x => ?_)
  · rw [← inf_iSup_eq, hU, inf_top_eq]
  · rw [map_zero]
    change moduleRes Q inf_le_left
      (g.app W (sheafTensorSection L J W (z ⊗ₜ[Γ(C.X, W)] y))) = 0
    rw [inverseLineHom_restrict]
    have hres := (PresheafOfModules.naturality_apply
      ((PresheafOfModules.sheafificationAdjunction (𝟙 C.X.ringCatSheaf.val)).unit.app
        (PresheafOfModules.Monoidal.tensorObj (R := C.X.presheaf) L.val J.val))
      (homOfLE (inf_le_left : W ⊓ U x ≤ W)).op
      (z ⊗ₜ[Γ(C.X, W)] y)).symm
    change moduleRes (sheafTensor L J) inf_le_left
        (sheafTensorSection L J W (z ⊗ₜ[Γ(C.X, W)] y)) =
      sheafTensorSection L J (W ⊓ U x)
        (moduleRes L inf_le_left z ⊗ₜ[Γ(C.X, W ⊓ U x)]
          moduleRes J inf_le_left y) at hres
    rw [hres]
    exact arithmeticSerreTargetMap_ideal_unit_local C ι hI x x (W ⊓ U x)
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right) _ _

/-- The actual inverse-ideal arrow, factored through the actual insertion
kernel by its universal property, not an independently selected isomorphism. -/
def arithmeticSerreTargetIdealKernelMap
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) :
    arithmeticSerreTarget C (SheafOfModules.unit C.X.ringCatSheaf)
      (originalUnit_locallyRankOne C.X) ⟶
    twistDown ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI) :=
  kernel.lift _
    (arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
      (immersionIdealInclusion ι))
    (arithmeticSerreTargetMap_ideal_comp_restriction_zero C ι hI)

/-- Exact global original-arrow attachment; it does not assert residue
perfection, a trace normalization, or any metric comparison. -/
@[reassoc] theorem arithmeticSerreTargetIdealKernelMap_comp_inclusion
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) :
    arithmeticSerreTargetIdealKernelMap C ι hI ≫
      kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app
        (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)) =
    arithmeticSerreTargetMap C hI (originalUnit_locallyRankOne C.X)
      (immersionIdealInclusion ι) :=
  kernel.lift_ι _ _ _

/-- The actual globally factored kernel map carries the original normalized
section representative to the original ideal-tensor representative. -/
private theorem arithmeticSerreTargetIdealKernelMap_section
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) (k j : C.X) (W : C.X.Opens)
    (hI_W : W ≤ lineInverseCover (immersionIdealSheaf ι) hI k)
    (hO_W : W ≤ lineInverseCover (SheafOfModules.unit C.X.ringCatSheaf)
      (originalUnit_locallyRankOne C.X) j) (z : Γ(omegaAdj C, W)) :
    (arithmeticSerreTargetIdealKernelMap C ι hI).app W
      (sheafTensorSection (omegaAdj C)
        (lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
          (originalUnit_locallyRankOne C.X)) W
        (z ⊗ₜ[Γ(C.X, W)] originalUnitInverseOne j W hO_W)) =
    (twistDownIdealTensorIso ι (arithmeticSerreTarget C (immersionIdealSheaf ι) hI)
      (arithmeticSerreTarget_locallyRankOne C (immersionIdealSheaf ι) hI)).hom.app W
      (sheafTensorSection (immersionIdealSheaf ι)
        (arithmeticSerreTarget C (immersionIdealSheaf ι) hI) W
        (originalLineGenerator (immersionIdealSheaf ι) hI k W hI_W ⊗ₜ[Γ(C.X, W)]
          sheafTensorSection (omegaAdj C) (lineInverse (immersionIdealSheaf ι) hI) W
            (z ⊗ₜ[Γ(C.X, W)]
              originalInverseGenerator (immersionIdealSheaf ι) hI k W hI_W))) := by
  let S := arithmeticSerreTarget C (immersionIdealSheaf ι) hI
  let q := (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app S
  have hinj : Function.Injective
      (((SheafOfModules.evaluation C.X.ringCatSheaf (op W)).map (kernel.ι q))) :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  apply hinj
  have hf := congrArg (fun m => m.app W
    (sheafTensorSection (omegaAdj C)
      (lineInverse (SheafOfModules.unit C.X.ringCatSheaf)
        (originalUnit_locallyRankOne C.X)) W
      (z ⊗ₜ[Γ(C.X, W)] originalUnitInverseOne j W hO_W)))
    (arithmeticSerreTargetIdealKernelMap_comp_inclusion C ι hI)
  exact hf.trans (arithmeticSerreTargetMap_ideal_section C ι hI k j W hI_W hO_W z)

private def originalInverseFrame {X : Scheme.{0}} (L : X.Modules)
    (hL : LocallyRankOne L) (i : X) :
    ModuleTrivialOn (lineInverse L hL) (lineInverseCover L hL i) where
  e W hW := originalInverseCoordinate L hL i W hW
  res W W' hW h s :=
    chartSections_res (inverseLineFrameCocycle (lineInverseCover L hL)
      (lineInverseOriginalCoordinates L hL)) i hW h s

/-- The canonical kernel factor is an isomorphism. Local bijectivity is
proved on the actual original frames using the primitive image above; no
comparison iso, trace normalization or finite duality is assumed. -/
theorem arithmeticSerreTargetIdealKernelMap_isIso
    {K : Type} [Field K] [NumberField K] (C : LCIProjectiveFlatRelativeCurve K)
    {D : Scheme.{0}} (ι : D ⟶ C.X)
    (hI : LocallyRankOne (immersionIdealSheaf ι)) :
    IsIso (arithmeticSerreTargetIdealKernelMap C ι hI) := by
  let I := immersionIdealSheaf ι
  let O := SheafOfModules.unit C.X.ringCatSheaf
  let hO := originalUnit_locallyRankOne C.X
  let T := arithmeticSerreTarget C O hO
  let hT := arithmeticSerreTarget_locallyRankOne C O hO
  let S := arithmeticSerreTarget C I hI
  let hS := arithmeticSerreTarget_locallyRankOne C I hI
  let L := omegaAdj C
  let hL := omegaAdj_locallyRankOne C
  let U : C.X → C.X.Opens := fun x =>
    lineInverseCover I hI x ⊓ (lineInverseCover O hO x ⊓
      (lineInverseCover L hL x ⊓ lineInverseCover T hT x))
  have hU : (⨆ x, U x) = ⊤ := by
    apply top_unique
    intro x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨x, (hI x).choose_spec.1, (hO x).choose_spec.1,
        (hL x).choose_spec.1, (hT x).choose_spec.1⟩
  let AI : ∀ x, ModuleTrivialOn I (U x) := fun x =>
    (lineInverseOriginalCoordinates I hI x).mono inf_le_left
  let AL : ∀ x, ModuleTrivialOn L (U x) := fun x =>
    (lineInverseOriginalCoordinates L hL x).mono
      (inf_le_right.trans (inf_le_right.trans inf_le_left))
  let AJ : ∀ x, ModuleTrivialOn (lineInverse I hI) (U x) := fun x =>
    (originalInverseFrame I hI x).mono inf_le_left
  let eS := tensorLineFrameIso U AL AJ hU
  let AS : ∀ x, ModuleTrivialOn S (U x) := fun x => {
    e := fun W hW => tensorLineCoordinate U AL AJ hU x W hW
    res := fun W W' hW h s => by
      change chartSections
          (productChartCocycle (lineFrameCocycle U AL) (lineFrameCocycle U AJ)) x
          (h.trans hW) (eS.hom.app W' (moduleRes S h s)) =
        resO h (chartSections
          (productChartCocycle (lineFrameCocycle U AL) (lineFrameCocycle U AJ)) x
          hW (eS.hom.app W s))
      have hn := inverseLineHom_restrict (X := C.X)
        (F := sheafTensor L (lineInverse I hI))
        (G := chartModule U (productChartCocycle
          (lineFrameCocycle U AL) (lineFrameCocycle U AJ)))
        eS.hom (W := W) (W' := W') h
        (show Γ(sheafTensor L (lineInverse I hI), W) from s)
      exact (congrArg (chartSections
        (productChartCocycle (lineFrameCocycle U AL) (lineFrameCocycle U AJ)) x
        (h.trans hW)) hn.symm).trans
          (chartSections_res _ x hW h (eS.hom.app W s)) }
  let f := arithmeticSerreTargetIdealKernelMap C ι hI
  apply sheafMap_isIso_of_cover U hU f
  intro x W hW
  let hi : W ≤ lineInverseCover I hI x := hW.trans inf_le_left
  let ho : W ≤ lineInverseCover O hO x := hW.trans (inf_le_right.trans inf_le_left)
  let ht : W ≤ lineInverseCover T hT x :=
    hW.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  let z := ((AL x).e W hW).symm 1
  let a := originalLineGenerator I hI x W hi
  let v := originalInverseGenerator I hI x W hi
  let b := sheafTensorSection L (lineInverse I hI) W (z ⊗ₜ[Γ(C.X, W)] v)
  let t := sheafTensorSection I S W (a ⊗ₜ[Γ(C.X, W)] b)
  let s := sheafTensorSection L (lineInverse O hO) W
    (z ⊗ₜ[Γ(C.X, W)] originalUnitInverseOne x W ho)
  let e := twistDownIdealTensorIso ι S hS
  let c0 := (lineInverseOriginalCoordinates T hT x).e W ht
  let cI := tensorLineCoordinate U AI AS hU x W hW
  let cK : Γ(twistDown ι S, W) ≃ₗ[Γ(C.X, W)] Γ(C.X, W) :=
    (((SheafOfModules.evaluation C.X.ringCatSheaf (op W)).mapIso
      e.symm) ≪≫ cI.toModuleIso).toLinearEquiv
  have ha : (AI x).e W hW a = 1 := LinearEquiv.apply_symm_apply _ _
  have hz : (AL x).e W hW z = 1 := LinearEquiv.apply_symm_apply _ _
  have hv : (AJ x).e W hW v = 1 := LinearEquiv.apply_symm_apply _ _
  have hb : (AS x).e W hW b = 1 := by
    have hc := tensorLineCoordinate_tmul U AL AJ hU x W hW z v
    change (AS x).e W hW b = (AL x).e W hW z * (AJ x).e W hW v at hc
    exact hc.trans (by rw [hz, hv, mul_one])
  have hct : cI t = 1 := by
    have hc := tensorLineCoordinate_tmul U AI AS hU x W hW a b
    exact hc.trans (by rw [ha, hb, mul_one])
  have hK : cK (e.hom.app W t) = 1 := by
    have he := congrArg (fun m : sheafTensor I S ⟶ sheafTensor I S => m.app W t)
      e.hom_inv_id
    change e.inv.app W (e.hom.app W t) = t at he
    change cI (e.inv.app W (e.hom.app W t)) = 1
    rw [he]
    exact hct
  have hf : f.app W s = e.hom.app W t :=
    arithmeticSerreTargetIdealKernelMap_section C ι hI x x W hi ho z
  let g : Γ(C.X, W) →ₗ[Γ(C.X, W)] Γ(C.X, W) := {
    toFun := fun u => cK (f.app W (c0.symm u))
    map_add' u v := by rw [map_add, map_add, map_add]
    map_smul' r u := by
      rw [map_smul, Scheme.Modules.Hom.app_smul, map_smul]
      rfl }
  let r := c0 s
  have hgr : g r = 1 := by
    change cK (f.app W (c0.symm (c0 s))) = 1
    rw [LinearEquiv.symm_apply_apply, hf]
    exact hK
  have hr : r * g 1 = 1 := by
    have h := g.map_smul r (1 : Γ(C.X, W))
    simpa only [smul_eq_mul, mul_one, hgr] using h.symm
  have hleft (u : Γ(C.X, W)) : r * g u = u := by
    have h : g u = u * g 1 := by
      simpa only [smul_eq_mul, mul_one] using g.map_smul u (1 : Γ(C.X, W))
    rw [h]
    calc
      r * (u * g 1) = u * (r * g 1) := by ring
      _ = u := by rw [hr, mul_one]
  have hbij : Function.Bijective g := by
    constructor
    · intro u v huv
      rw [← hleft u, ← hleft v, huv]
    · intro u
      refine ⟨u • r, ?_⟩
      rw [map_smul, hgr, smul_eq_mul, mul_one]
  constructor
  · intro u v huv
    apply c0.injective
    apply hbij.1
    change cK (f.app W (c0.symm (c0 u))) = cK (f.app W (c0.symm (c0 v)))
    simpa only [LinearEquiv.symm_apply_apply] using congrArg cK huv
  · intro u
    obtain ⟨r, hr⟩ := hbij.2 (cK u)
    refine ⟨c0.symm r, ?_⟩
    apply cK.injective
    exact hr

end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut found := 0
  for (name, _) in env.constants.toList do
    if name.toString.endsWith ".arithmeticSerreTargetMap_ideal_section" ||
        name.toString.endsWith ".arithmeticSerreTargetMap_ideal_comp_restriction_zero" ||
        name.toString.endsWith ".arithmeticSerreTargetIdealKernelMap_comp_inclusion" ||
        name.toString.endsWith ".arithmeticSerreTargetIdealKernelMap_section" ||
        name.toString.endsWith ".arithmeticSerreTargetIdealKernelMap_isIso" then
      found := found + 1
      let axioms ← Lean.collectAxioms name
      logInfo m!"{name}: {axioms}"
      unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
        throwError "Unexpected axiom in {name}: {axioms}"
  unless found == 5 do
    throwError "Expected five actual-arrow declarations, found {found}"
