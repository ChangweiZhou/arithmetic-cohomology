module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedShortExact

/-!
# BOTH original Cartier quotient filtrations are genuine short exact rows

The E-before-F filtration is now sourced as a true `ShortExact`
of ORIGINAL supported O_X-module sheaves:
  0 -> Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N) -> 0.

The opposite original order is independently short exact by the SAME
specialization with E/F interchanged. Its middle object is
Q_{F,E}(N), but the actual ORIGINAL double-kernel sheaf
interchange already constructs an isomorphism
Q_{E,F}(N) ≅ Q_{F,E}(N)
compatible with the canonical quotient projection out of N.

We transport the opposite exact diagram along THAT geometric
cokernel swap to obtain a second true original short exact row
over precisely the SAME middle sheaf Q_{E,F}(N):
  0 -> Q_F(N(-E)) -> Q_{E,F}(N) -> Q_E(N) -> 0.

No unrelated equivalence classes of lines, independent
middle models, or chosen determinant scalar are used.
The genuine sheaf-level quotient maps constructed in Round 20
are preserved exactly. This is the two-filtration geometric
source for the eventual Koszul-signed determinant exchange.

No finite projective H0 of Q_total, no H1-acyclicity
and no signed S6 integral determinant comparison is asserted.
ALL Lean source new this round is UNCOMPILED.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL other ordered supported filtration, with the SAME
literal global quotient sheaf as the E-before-F filtration.
Both arrows are the original geometric maps of Round 20. -/
def originalDoubleSupportedOtherShortComplex
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex C.X.Modules :=
  ShortComplex.mk
    (originalOtherInnerSupportToDoubleQuotient C E F N hN)
    (originalDoubleSupportedQuotientToFirst C E F N hN)
    (originalOtherDoubleSupportedFiltration_zero C E F N hN)

/-- The original F-before-E supported ShortComplex transports
to the SAME Q_{E,F}(N) by the ACTUAL cokernel-isomorphism of
the original double-kernel insertion square. Both ends stay
the original finite-flat supported sheaves and are identical. -/
noncomputable def originalDoubleSupportedOtherShortComplexIso
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalDoubleSupportedShortComplex C F E N hN ≅
      originalDoubleSupportedOtherShortComplex C E F N hN :=
  ShortComplex.isoMk
    (Iso.refl _)
    (originalDoubleSupportedQuotientSwap C E F N hN).symm
    (Iso.refl _)
    (by
      -- Q_F(N(-E)) -> Q_FE -> Q_EF is, by definition,
      -- the original opposite-order supported inclusion.
      change
        originalOtherInnerSupportToDoubleQuotient C E F N hN =
          originalInnerSupportToDoubleQuotient C F E N hN ≫
            (originalDoubleSupportedQuotientSwap C E F N hN).inv
      rfl)
    (by
      -- Q_FE -> Q_EF -> Q_E is the original Q_FE -> Q_E,
      -- because the original order change is an isomorphism.
      change
        (originalDoubleSupportedQuotientSwap C E F N hN).inv ≫
          ((originalDoubleSupportedQuotientSwap C E F N hN).hom ≫
            originalDoubleSupportedQuotientToLast C F E N) =
          originalDoubleSupportedQuotientToLast C F E N
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp])

/-- The SECOND original global supported quotient filtration
is SHORT EXACT, with its middle literally the SAME
Q_{E,F}(N) as the first. Exactness and the two endpoint
mono/epi properties follow from the proved first-order
ShortExact and the actual original quotient-order iso. -/
theorem originalDoubleSupportedOtherShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedOtherShortComplex C E F N hN).ShortExact :=
  ShortComplex.shortExact_of_iso
    (originalDoubleSupportedOtherShortComplexIso C E F N hN)
    (originalDoubleSupportedShortExact C F E N hN)

end ArithCoh.DRR.Divisor
