import RequestProject.Archimedean.OriginalClosedImmersionIdealComparison
import RequestProject.Archimedean.ComplexFibreOriginalPointIdealFrames
import RequestProject.Archimedean.ComplexFibreOriginalFirstInsertionImage
import RequestProject.DRR.Divisor.InsertionKernelLocalFrames
import RequestProject.SheafCohomology.AbelianSheafExt

/-! Actual local frames of the original point twist and first-quotient H1.
The point ideal is transported through the canonical original image comparison
and actual adjunction-unit kernel. No frame of the sought twist is supplied. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual unit insertion kernel is the original point-ideal module, through
its original closed image and the canonical pullback unit comparison. -/
def complexFibreOriginalPointUnitKernelIdealIso (p : ComplexRationalPoint C σ) :
    twistDown p.val (SheafOfModules.unit (complexFibre C σ).ringCatSheaf) ≅
      p.val.ker.toModules := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  let e := asIso (C := (Spec (CommRingCat.of ℂ)).Modules)
    (SheafOfModules.pullbackObjUnitToUnit p.val.toRingCatSheafHom)
  exact (kernelCompMono
      ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app
        (SheafOfModules.unit (complexFibre C σ).ringCatSheaf))
      ((Scheme.Modules.pushforward p.val).map e.hom)).symm ≪≫
    kernelIsoOfEq (unit_app_unit_comp p.val) ≪≫
    originalClosedImmersion_idealModulesIso p.val

/-- Original smoothness produces genuine frames of the actual unit kernel. -/
theorem complexFibreOriginalPointUnitKernel_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) :
    LocallyRankOne
      (twistDown p.val (SheafOfModules.unit (complexFibre C σ).ringCatSheaf)) :=
  locallyRankOne_of_iso (complexFibreOriginalPointUnitKernelIdealIso C σ p)
    (complexFibreOriginalPointIdeal_locallyRankOne C σ hSmooth p)

/-- The actual twist of the original pulled-back coefficient has local frames,
derived from original smoothness and the original coefficient's own frames. -/
theorem complexFibreOriginalPointTwist_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L) :
    LocallyRankOne (twistDown p.val (complexLine C σ L)) :=
  locallyRankOne_twistDown_of_unitKernelFrames p.val (complexLine C σ L)
    (complexLine_locallyRankOne C σ L hL)
    (complexFibreOriginalPointUnitKernel_locallyRankOne C σ hSmooth p)

/-- The same supported map already constructed on the original first quotient
is now an isomorphism, using the derived actual twist frames. -/
theorem complexFibreOriginalFirstInsertionSupportedMap_isIso
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L) :
    IsIso (complexFibreOriginalFirstInsertionSupportedMap C σ p q L) := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  haveI : Epi (complexFibreOriginalFirstRestrictionUnit C σ p q L) :=
    closedImmersion_unit_epi p.val (twistDown q.val (complexLine C σ L))
      (complexFibreOriginalPointTwist_locallyRankOne C σ hSmooth q L hL)
  exact inferInstanceAs (IsIso (Abelian.factorThruCoimage
    (complexFibreOriginalFirstRestrictionUnit C σ p q L)))

/-- H1 of the first original quotient vanishes, including at coincident points.
The actual coefficient-twist frames are produced, not assumed. -/
theorem complexFibreOriginalPointInsertionFiltration_first_H1_subsingleton
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (p q : ComplexRationalPoint C σ) (L : C.X.Modules) (hL : LocallyRankOne L) :
    Subsingleton ((modAb
      (complexFibreOriginalPointInsertionFiltration C σ p q L).X₁).H' 1 ⊤) :=
  complexFibreOriginalPointInsertionFiltration_first_H1_of_twistFrames C σ p q L
    (complexFibreOriginalPointTwist_locallyRankOne C σ hSmooth q L hL)

end ArithCoh.Archimedean
