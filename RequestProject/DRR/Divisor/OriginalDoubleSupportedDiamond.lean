module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCechFiltration

/-!
# The TWO genuine finite-flat support filtrations share the SAME total quotient

The original geometric sheaf Q_{E,F}(N) = coker(N(-F)(-E) -> N)
is now constructed globally. The earlier modules realize:
   Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N)
and prove that its composite is zero.

The other insertion order gives
   Q_F(N(-E)) -> Q_{F,E}(N) -> Q_E(N).
The actual double-kernel isomorphism induces the canonical
global quotient isomorphism Q_{E,F}(N) ≅ Q_{F,E}(N).

We transport that SECOND real supported filtration back to the
SAME fixed original global quotient Q_{E,F}(N), so both
filtrations now have the literal same middle original
O_X-module sheaf and actual geometric maps:

   Q_E(N(-F))  ----> Q_{E,F}(N) ----> Q_F(N)
   Q_F(N(-E))  ----> Q_{E,F}(N) ----> Q_E(N)

Each side is built from original single-divisor restriction sheaves,
not fake arbitrary affine R-projective quotients. Their zeros follow
from the already-proved original short complexes and the
canonical quotient isomorphism, without assuming CUBE.

These are genuinely supported SHEAF-level filtration diagrams.
Projective H0 of the TOTAL quotient, the graded determinant
comparison of the two finite-flat H0 exact rows, Koszul signs,
and S6 two-stage insertion equality are still outstanding.

Lean source only, no compilation or axiom audit run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original opposite-order F-supported subquotient is included
in the SAME global quotient Q_{E,F}(N), via the uniquely induced
cokernel order-swap isomorphism. The map uses the original
supported sheaf of N(-E), not a chosen determinant-line scalar. -/
def originalOtherInnerSupportToDoubleQuotient
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    restrictQuot F.ι (twistDown E.ι N) ⟶
      originalDoubleSupportedQuotient C E F N :=
  originalInnerSupportToDoubleQuotient C F E N hN ≫
    (originalDoubleSupportedQuotientSwap C E F N hN).inv

/-- The original opposite-order supported filtration
  Q_F(N(-E)) -> Q_{E,F}(N) -> Q_E(N)
has zero composite as an ACTUAL original O_X-module sheaf
morphism. It is transported from the previously proved
true original short-complex zero, not imposed as a
generic exactness assumption or Picard-class equation. -/
theorem originalOtherDoubleSupportedFiltration_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalOtherInnerSupportToDoubleQuotient C E F N hN ≫
      originalDoubleSupportedQuotientToFirst C E F N hN = 0 := by
  let e := originalDoubleSupportedQuotientSwap C E F N hN
  change (originalInnerSupportToDoubleQuotient C F E N hN ≫ e.inv) ≫
    (e.hom ≫ originalDoubleSupportedQuotientToLast C F E N) = 0
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    (originalDoubleSupportedFiltration_zero C F E N hN)

end ArithCoh.DRR.Divisor
