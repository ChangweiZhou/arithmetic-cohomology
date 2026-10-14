module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedFiltrationCore

/-! Original C/E/F/N supported restriction diagram, reusing accepted kernel/cokernel maps. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL second one-step supported F-quotient is the
actual categorical cokernel of N(-F)->N, with its
original restriction map normalization. -/
noncomputable def originalOuterCokernelIsoSupport
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    cokernel (originalDoubleKernelOuterMap C E F N) ≅
      restrictQuot F.ι N :=
  (cokernelIsCokernel (originalDoubleKernelOuterMap C E F N)).coconePointUniqueUpToIso
    (originalOuterSupportIsCokernel C E F N hN)

/-- The original last-supported restriction N -> Q_F(N)
is the canonical cokernel projection under the UNIQUE
original geometric cokernel isomorphism. -/
theorem originalOuterCokernelIsoSupport_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    cokernel.π (originalDoubleKernelOuterMap C E F N) ≫
      (originalOuterCokernelIsoSupport C E F N hN).hom =
        (insertionSequence F.ι N).g := by
  exact (cokernelIsCokernel
    (originalDoubleKernelOuterMap C E F N)).comp_coconePointUniqueUpToIso_hom
      (originalOuterSupportIsCokernel C E F N hN) WalkingParallelPair.one

/-- The ACTUAL original E-supported / double-quotient /
F-supported geometric sequence, with the previously proved
zero composite and actual maps rather than arbitrary
short-complex intermediates. -/
def originalDoubleSupportedShortComplex
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex C.X.Modules :=
  ShortComplex.mk
    (originalInnerSupportToDoubleQuotient C E F N hN)
    (originalDoubleSupportedQuotientToLast C E F N)
    (originalDoubleSupportedFiltration_zero C E F N hN)

/-- The original categorical cokernel short exact sequence is
isomorphic AS A WHOLE DIAGRAM to the original two supported
finite-flat quotient sheaves. The middle is literally the
unchanged original total cokernel; all comparison maps are
constructed by the original short-exact Cartier sequences. -/
noncomputable def originalDoubleSupportedShortComplexIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleRawCokernelShortComplex C E F N ≅
      originalDoubleSupportedShortComplex C E F N hN :=
  ShortComplex.isoMk
    (originalInnerCokernelIsoSupport C E F N hN)
    (Iso.refl _)
    (originalOuterCokernelIsoSupport C E F N hN)
    (by
      -- The original supported injection is by DEFINITION
      -- e_inner.inv followed by the raw categorical cokernel map.
      -- Transporting forward through e_inner cancels this inverse.
      change
        (originalInnerCokernelIsoSupport C E F N hN).hom ≫
          ((originalInnerCokernelIsoSupport C E F N hN).inv ≫
            (originalDoubleRawCokernelShortComplex C E F N).f) =
        (originalDoubleRawCokernelShortComplex C E F N).f ≫ 𝟙 _
      rw [← Category.assoc,
        Iso.hom_inv_id, Category.id_comp, Category.comp_id])
    (by
      -- The second ShortComplex comparison square has orientation
      -- target.g = raw.g >> outerIso.hom. Prove its SYMMETRIC form
      -- after precomposition by the true epic canonical quotient.
      change
        originalDoubleSupportedQuotientToLast C E F N =
          (originalDoubleRawCokernelShortComplex C E F N).g ≫
            (originalOuterCokernelIsoSupport C E F N hN).hom
      symm
      apply (cancel_epi
        (cokernel.π (originalOrderedSheafInjection C E F N))).1
      calc
        cokernel.π (originalOrderedSheafInjection C E F N) ≫
            ((originalDoubleRawCokernelShortComplex C E F N).g ≫
              (originalOuterCokernelIsoSupport C E F N hN).hom) =
          (cokernel.π (originalOrderedSheafInjection C E F N) ≫
              (originalDoubleRawCokernelShortComplex C E F N).g) ≫
                (originalOuterCokernelIsoSupport C E F N hN).hom := by
                  rw [Category.assoc]
        _ = cokernel.π (originalDoubleKernelOuterMap C E F N) ≫
              (originalOuterCokernelIsoSupport C E F N hN).hom := by
                  change
                    (cokernel.π _ ≫
                      cokernel.map
                        (originalOrderedSheafInjection C E F N)
                        (originalDoubleKernelOuterMap C E F N)
                        (originalDoubleKernelInnerMap C E F N)
                        (𝟙 _) (by
                          simpa only [Category.comp_id] using
                            (originalDoubleKernelInnerOuter_comp C E F N).symm)) ≫ _ = _
                  simp only [cokernel.map, cokernel.π_desc,
                    Category.id_comp]
        _ = (insertionSequence F.ι N).g :=
              originalOuterCokernelIsoSupport_projection C E F N hN
        _ = cokernel.π (originalOrderedSheafInjection C E F N) ≫
              originalDoubleSupportedQuotientToLast C E F N :=
              (originalDoubleSupportedQuotientToLast_projection C E F N).symm)

/-- The ORIGINAL finite-flat E/F supported sheaf filtration
is SHORT EXACT, not merely a complex. It is transported
from the PINNED genuine cokernel-composition theorem
via the ACTUAL geometric cokernel isomorphisms, retaining
the exact original supported sheaf objects and maps. -/
theorem originalDoubleSupportedShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedShortComplex C E F N hN).ShortExact :=
  ShortComplex.shortExact_of_iso
    (originalDoubleSupportedShortComplexIso C E F N hN)
    (originalDoubleRawCokernel_shortExact C E F N hN)

end ArithCoh.DRR.Divisor
