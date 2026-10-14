module

public import RequestProject.DRR.Divisor.OriginalDoubleInsertionCokernelCore

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedDiamond
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedExactSequence
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# Genuine SHORT EXACT original global double-Cartier supported filtration

This is the original D2 short-exact sheaf sequence for the two
REAL finite-flat divisors E,F, the true line sheaf N, and the
original total geometric quotient
  Q := coker(N(-F)(-E) -> N).

We DO NOT merely declare exactness from its zero composite.
First, the pinned `kernelCokernelCompSequence_exact` supplies
exactness for the cokernel portion of the composite:
  coker(N(-F)(-E) -> N(-F))
     -> coker(N(-F)(-E) -> N)
     -> coker(N(-F) -> N).

The FIRST arrow is mono, because the original outer inclusion
N(-F) -> N is mono: its commutative original-inclusion square
is a PULLBACK, so the pinned
`Abelian.mono_cokernel_map_of_isPullback` applies.
The LAST arrow is epi by the actual long-exact cokernel endpoint.

Finally, the existing genuine original
`ShortExact.gIsCokernel` identifies those two outer
cokernel objects with the original supported sheaves:
  Q_E(N(-F)) = i_{E*} i_E^* N(-F)
  Q_F(N)     = i_{F*} i_F^* N.
Transporting the raw short exact diagram across these
uniquely determined categorical cokernel isos gives the
SPECIFIC original sheaf sequence
  0 -> Q_E(N(-F)) -> Q -> Q_F(N) -> 0.

The opposite F/E order follows from the SAME original theorem
and is transported to the SAME Q via the already constructed
cokernel order-change isomorphism.

This resolves the sheaf-level original ShortExact obligation AS
UNCOMPILED LEAN SOURCE; it is not a certified kernel theorem.
H0 total finiteness/projectivity/H1 vanishing, S6 integral
determinant transports and graded Koszul exchange are next.
No Lean compilation or axiom audit was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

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
                        (𝟙 _) _ ) ≫ _ = _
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
