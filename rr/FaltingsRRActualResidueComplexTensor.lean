import FaltingsRRActualResiduePointTensorSequential

/-! SAME original native residue point tensor on the actual complex fibre.
Immediate canonical metric consumer: apply the accepted global e to the
FIRST genuine complex omegaAdj factor and the actual Cartier metric to the
SECOND inverse-ideal factor. No point/base-change/tensor scalar is assumed. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
namespace ArithCoh.Faltings.RiemannRochConstruction
private theorem residueComplexTensorTriangle {D : Type*} [Category D]
    {P Q R S T : D} (a : P ≅ R) (b : R ≅ S) (t : Q ≅ S) (l : T ≅ R) :
    (a ≪≫ b ≪≫ t.symm).hom ≫ t.hom =
      (a ≪≫ l.symm).hom ≫ (l ≪≫ b).hom := by
  simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- The actual complex point factor pulled back from ANY original sheaf,
with the SAME produced arithmetic/complex support square. -/
def actualHorizontalResidueComplexFactorSheafIso (F : C.X.Modules) :
    (Scheme.Modules.pullback (actualHorizontalResidueSupportPoint C E σ i).val).obj
      (complexLine C.toProjectiveFlatRelativeCurve σ F) ≅
    (Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)).obj F :=
  (Scheme.Modules.pullbackComp (actualHorizontalResidueSupportPoint C E σ i).val
    (complexFibreι C.toProjectiveFlatRelativeCurve σ)).app F ≪≫
    (Scheme.Modules.pullbackCongr (actualHorizontalResidueDivisorPoint_arithmetic C E σ i)).app F

/-- Sheaf-level version of the already accepted literal native point iso. -/
def actualHorizontalResidueComplexNativeSheafIso :
    (Scheme.Modules.pullback (actualHorizontalResidueSupportPoint C E σ i).val).obj
      (complexLine C.toProjectiveFlatRelativeCurve σ (actualHorizontalResidueLine C E)) ≅
    (Scheme.Modules.pullback (actualHorizontalResidueDivisorPoint C E σ i)).obj
      (actualHorizontalResidueRestriction C E) :=
  actualHorizontalResidueComplexFactorSheafIso C E σ i (actualHorizontalResidueLine C E) ≪≫
    (Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ i) E.ι).symm.app
      (actualHorizontalResidueLine C E)

/-- The SAME old actual moduleSpecGamma fibre comparison,not an additional
fibre identification. The equality retains its canonical composition maps. -/
theorem actualHorizontalResidueComplexNativeSheafIso_gamma :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (actualHorizontalResidueComplexNativeSheafIso C E σ i) =
    actualHorizontalResidueComplexPointFibreIso C E σ i := by
  apply Iso.ext
  simp only [actualHorizontalResidueComplexNativeSheafIso,
    actualHorizontalResidueComplexFactorSheafIso,actualHorizontalResidueComplexPointFibreIso,
    Functor.mapIso_hom,Iso.trans_hom,Functor.map_comp,Category.assoc]

/-- Actual complex tensor point arrow on the TRUE complexLine omegaAdj(E),
with genuine complex omegaAdj and inverse-Cartier pullbacks as factors. -/
def actualHorizontalResidueComplexTensorSheafIso :
    (Scheme.Modules.pullback (actualHorizontalResidueSupportPoint C E σ i).val).obj
      (complexLine C.toProjectiveFlatRelativeCurve σ (actualHorizontalResidueLine C E)) ≅
    sheafTensor
      ((Scheme.Modules.pullback (actualHorizontalResidueSupportPoint C E σ i).val).obj
        (complexLine C.toProjectiveFlatRelativeCurve σ (omegaAdj C)))
      ((Scheme.Modules.pullback (actualHorizontalResidueSupportPoint C E σ i).val).obj
        (complexLine C.toProjectiveFlatRelativeCurve σ
          (lineInverse (immersionIdealSheaf E.ι) E.cartier))) :=
  actualHorizontalResidueComplexFactorSheafIso C E σ i (actualHorizontalResidueLine C E) ≪≫
    originalTensorPullbackIso (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
      (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
      (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E) ≪≫
    (sheafTensorIso
      (actualHorizontalResidueComplexFactorSheafIso C E σ i (omegaAdj C))
      (actualHorizontalResidueComplexFactorSheafIso C E σ i
        (lineInverse (immersionIdealSheaf E.ι) E.cartier))).symm

/-- WHOLE actual native/complex tensor triangle commutes. After this arrow,
the accepted global omegaAdjKaehlerIso can act on the FIRST actual complex
factor;no arithmetic/complex point or tensor compatibility premise remains. -/
theorem actualHorizontalResidueComplexTensorSheafIso_native_triangle :
    (actualHorizontalResidueComplexTensorSheafIso C E σ i).hom ≫
      (sheafTensorIso
        (actualHorizontalResidueComplexFactorSheafIso C E σ i (omegaAdj C))
        (actualHorizontalResidueComplexFactorSheafIso C E σ i
          (lineInverse (immersionIdealSheaf E.ι) E.cartier))).hom =
    (actualHorizontalResidueComplexNativeSheafIso C E σ i).hom ≫
      (actualHorizontalResiduePointTensorIso C E σ i).hom := by
  exact residueComplexTensorTriangle
    (actualHorizontalResidueComplexFactorSheafIso C E σ i (actualHorizontalResidueLine C E))
    (originalTensorPullbackIso (actualHorizontalResidueDivisorPoint C E σ i ≫ E.ι)
      (actualResidueFrameOpen C E) (actualResidueOmegaCoordinates C E)
      (actualResidueInverseCoordinates C E) (actualResidueFrameOpen_covers C E))
    (sheafTensorIso
      (actualHorizontalResidueComplexFactorSheafIso C E σ i (omegaAdj C))
      (actualHorizontalResidueComplexFactorSheafIso C E σ i
        (lineInverse (immersionIdealSheaf E.ι) E.cartier)))
    ((Scheme.Modules.pullbackComp (actualHorizontalResidueDivisorPoint C E σ i) E.ι).app
      (actualHorizontalResidueLine C E))
/-- Genuine moduleSpecGamma complex tensor point iso,with its actual tensor
sheaf as target. The canonical global e acts on its first complex factor. -/
def actualHorizontalResidueComplexTensorPointIso :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (actualHorizontalResidueComplexTensorSheafIso C E σ i)

/-- WHOLE native/complex tensor square on actual complex point fibres,
retaining EXACTLY the previously published native point comparison. -/
theorem actualHorizontalResidueComplexTensorPointIso_native_triangle :
    (actualHorizontalResidueComplexTensorPointIso C E σ i).hom ≫
      (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (sheafTensorIso
          (actualHorizontalResidueComplexFactorSheafIso C E σ i (omegaAdj C))
          (actualHorizontalResidueComplexFactorSheafIso C E σ i
            (lineInverse (immersionIdealSheaf E.ι) E.cartier))).hom =
    (actualHorizontalResidueComplexPointFibreIso C E σ i).hom ≫
      (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (actualHorizontalResiduePointTensorIso C E σ i).hom := by
  have hg := congrArg Iso.hom (actualHorizontalResidueComplexNativeSheafIso_gamma C E σ i)
  have ht := congrArg (fun f => (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map f)
    (actualHorizontalResidueComplexTensorSheafIso_native_triangle C E σ i)
  simpa only [actualHorizontalResidueComplexTensorPointIso,Functor.mapIso_hom,
    Functor.map_comp,hg] using ht

end ArithCoh.Faltings.RiemannRochConstruction
