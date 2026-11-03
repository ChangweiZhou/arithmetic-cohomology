module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedExactSequence
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCech

/-!
# Actual global two-Cartier supported quotient filtration

The previous module constructs the ORIGINAL total geometric sheaf quotient
Q_{E,F}(N) = coker(N(-F)(-E) -> N), identifies E/F order swaps,
and proves both original supported restrictions factor through it.
The pinned kernel-cokernel composition exact sequence establishes
the natural three-stage filtration by the genuine one-step cokernels.

This file IDENTIFIES those one-step cokernels with the SAME ORIGINAL
finite-flat supported quotient sheaves used in `arithmeticInsertion`.
The isomorphism is forced by `ShortExact.gIsCokernel` of the
already-proved original sheaf insertion sequence, not a fresh
Picard class or basis-dependent determinant scalar.

Then the ORIGINAL E-supported quotient of N(-F) maps to the global
double quotient through the actual cokernel.map induced by
N(-F) -> N, and the ORIGINAL F-supported quotient receives its
actual total-quotient map. Their composition is zero, as a genuine
global O_X-module sheaf diagram. The pinned long exact
kernel/cokernel sequence is already available to obtain exactness;
these declarations make the ACTUAL support maps explicit.

The next D2 step is to pass this common supported filtration to
global H0, prove finite projectivity and the original determinant
lattice/graded Koszul equivalences, then compare two original
S6 arithmeticInsertion maps. Arbitrary affine restriction modules
are never declared finite projective in this module.

UNCOMPILED Lean source candidates, no axiom audit performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Exact identification of the original INNER Cartier cokernel with
the ACTUAL supported E-quotient sheaf of N(-F), using uniqueness
of the original cokernel colimit. Both source and target are
the original O_X-module sheaf objects. -/
noncomputable def originalInnerCokernelIsoSupport
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    cokernel (originalDoubleKernelInnerMap C E F N) ≅
      restrictQuot E.ι (twistDown F.ι N) :=
  (cokernelIsCokernel (originalDoubleKernelInnerMap C E F N)).coconePointUniqueUpToIso
    (originalInnerSupportIsCokernel C E F N hN)

/-- The original E-supported restriction is exactly the cokernel
projection, followed by the forced original sheaf isomorphism. -/
theorem originalInnerCokernelIsoSupport_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    cokernel.π (originalDoubleKernelInnerMap C E F N) ≫
      (originalInnerCokernelIsoSupport C E F N hN).hom =
        (insertionSequence E.ι (twistDown F.ι N)).g := by
  exact (cokernelIsCokernel
    (originalDoubleKernelInnerMap C E F N)).comp_coconePointUniqueUpToIso_hom
      (originalInnerSupportIsCokernel C E F N hN) WalkingParallelPair.one

/-- The converse original support map returns to the
original categorical cokernel projection, with NO scalar. -/
theorem originalInnerCokernelIsoSupport_inv_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (insertionSequence E.ι (twistDown F.ι N)).g ≫
      (originalInnerCokernelIsoSupport C E F N hN).inv =
        cokernel.π (originalDoubleKernelInnerMap C E F N) := by
  exact (cokernelIsCokernel
    (originalDoubleKernelInnerMap C E F N)).comp_coconePointUniqueUpToIso_inv
      (originalInnerSupportIsCokernel C E F N hN) WalkingParallelPair.one

/-- The actual inner supported E quotient maps INTO the common
global double-supported quotient, via the unique original cokernel
map induced by the real inclusion N(-F) -> N. Neither finite-flat
sum divisor nor an abstract comparison unit is assumed. -/
noncomputable def originalInnerSupportToDoubleQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    restrictQuot E.ι (twistDown F.ι N) ⟶
      originalDoubleSupportedQuotient C E F N :=
  (originalInnerCokernelIsoSupport C E F N hN).inv ≫
    cokernel.map
      (originalDoubleKernelInnerMap C E F N)
      (originalOrderedSheafInjection C E F N)
      (𝟙 _) (originalDoubleKernelOuterMap C E F N)
      (by
        simpa only [Category.id_comp] using
          originalDoubleKernelInnerOuter_comp C E F N)

/-- The composite of original inner restriction N(-F) -> Q_E(N(-F))
with the actual Q_E -> Q_{E,F} map equals the original
N(-F) -> N -> Q_{E,F} arrow. This is the explicit ORIGINAL
sheaf filtration square required for its S6 realization. -/
theorem originalInnerSupportToDoubleQuotient_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (insertionSequence E.ι (twistDown F.ι N)).g ≫
      originalInnerSupportToDoubleQuotient C E F N hN =
        originalDoubleKernelOuterMap C E F N ≫
          originalDoubleSupportedQuotientProjection C E F N := by
  unfold originalInnerSupportToDoubleQuotient
  rw [← Category.assoc,
    originalInnerCokernelIsoSupport_inv_projection C E F N hN]
  change cokernel.π _ ≫ cokernel.map _ _ _ _ _ = _
  simp only [cokernel.map, cokernel.π_desc]

/-- The original supported quotient filtration is a GENUINE complex
of O_X-module sheaves:
   Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N)
with zero composite. The proof reduces through the original
surjective E restriction to the actual short complex
N(-F) -> N -> Q_F(N), whose composite is already zero.
All maps and their source/targets are the genuine original
sheaf objects, not freely chosen cohomology lattices. -/
theorem originalDoubleSupportedFiltration_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalInnerSupportToDoubleQuotient C E F N hN ≫
      originalDoubleSupportedQuotientToLast C E F N = 0 := by
  have hSE := insertionSequence_shortExact E.ι
    (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)
  letI : Epi (insertionSequence E.ι (twistDown F.ι N)).g := hSE.epi_g
  apply (cancel_epi (insertionSequence E.ι (twistDown F.ι N)).g).1
  calc
    (insertionSequence E.ι (twistDown F.ι N)).g ≫
      (originalInnerSupportToDoubleQuotient C E F N hN ≫
        originalDoubleSupportedQuotientToLast C E F N) =
      ((insertionSequence E.ι (twistDown F.ι N)).g ≫
        originalInnerSupportToDoubleQuotient C E F N hN) ≫
          originalDoubleSupportedQuotientToLast C E F N := by
            rw [Category.assoc]
    _ = (originalDoubleKernelOuterMap C E F N ≫
          originalDoubleSupportedQuotientProjection C E F N) ≫
          originalDoubleSupportedQuotientToLast C E F N := by
            rw [originalInnerSupportToDoubleQuotient_projection
              C E F N hN]
    _ = originalDoubleKernelOuterMap C E F N ≫
          (originalDoubleSupportedQuotientProjection C E F N ≫
            originalDoubleSupportedQuotientToLast C E F N) := by
            rw [Category.assoc]
    _ = (insertionSequence F.ι N).f ≫ (insertionSequence F.ι N).g := by
            rw [originalDoubleSupportedQuotientToLast_projection C E F N]
            rfl
    _ = 0 := (insertionSequence F.ι N).zero

end ArithCoh.DRR.Divisor
