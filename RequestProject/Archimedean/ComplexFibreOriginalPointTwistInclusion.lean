import RequestProject.Archimedean.ComplexFibreOriginalPointTwistFrames
import RequestProject.Archimedean.OriginalClosedImmersionIdealInclusion

/-! The original point unit-kernel comparison preserves its literal insertion
inclusion into the original structure sheaf. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The actual point ideal equivalence preserves the original insertion map,
without choosing a scalar normalization or a replacement inclusion. -/
theorem complexFibreOriginalPointUnitKernelIdealIso_inclusion
    (p : ComplexRationalPoint C σ) :
    (complexFibreOriginalPointUnitKernelIdealIso C σ p).hom ≫
      p.val.ker.toModulesι =
    (insertionSequence p.val
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf)).f := by
  letI : IsClosedImmersion p.val := complexFibreOriginalPoint_isClosedImmersion C σ p
  change (complexFibreOriginalPointUnitKernelIdealIso C σ p).hom ≫
      p.val.ker.toModulesι =
    kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction p.val).unit.app
      (SheafOfModules.unit (complexFibre C σ).ringCatSheaf))
  simp only [complexFibreOriginalPointUnitKernelIdealIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, originalClosedImmersion_idealModulesIso_ambient,
    immersionIdealInclusion, kernelIsoOfEq_hom_comp_ι, kernelCompMono_inv,
    kernel.lift_ι]

end ArithCoh.Archimedean
