module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedBothShortExact
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCechFiltration
public import RequestProject.SerreLambda.CommonCechH0Naturality

/-!
# Original finite-flat quotient-filtration H0 maps in unchanged S6 models

The two real sheaf-level supported quotient filtrations are now
source as actual ShortExact sequences, BOTH with the literal same
total quotient Q_{E,F}(N). This module identifies their inclusion and
projection maps after applying the existing
`commonCechTruncationH0` equivalence on the SAME original ambient
Cech smart truncations.

For the E-before-F filtration the map
  H0_S6(Q_E(N(-F))) -> H0_S6(Q_total)
is precisely the original curve cohomology map induced by its actual
supported sheaf injection. Likewise the total quotient projection to
Q_F(N) has its original cohomology meaning.

The opposite-order supported injection and projection satisfy the
same original H0 naturality by the *same* common Cech functor, not by
postulating a new "quotient determinant" or discarding degree-one
cohomology of N.

This advances the original supported quotient filtration interface
toward finite-projective determinant data. It does NOT yet show the
three-term H0 row is exact/split, or Q_total has finite-projective H0
and vanishing H1: those need the cohomological long exact sequence
for the new global supported sheaf ShortExact, using known finite-flat
H1 vanishing. The Koszul-signed integral insertion remains open.

Source candidate, NO Lean compilation or axiom printing.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original E-supported sheaf inclusion is the SAME
map on original geometric H0 as its S6 Čech cycle map.
No scalar extension, chart support finiteness or chosen
determinant-line basis is assumed. -/
theorem originalDoubleSupportedH0_inner_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (commonCechTruncation C
      (restrictQuot E.ι (twistDown F.ι N)))) :
    commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N)
        ((originalDoubleSupportedCechFromInner C E F N hN).H0map x) =
      ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
        (originalInnerSupportToDoubleQuotient C E F N hN) 0
        (commonCechTruncationH0 C
          (restrictQuot E.ι (twistDown F.ι N)) x) :=
  commonCechTruncationH0_naturality C
    (originalInnerSupportToDoubleQuotient C E F N hN) x

/-- The original global Q_total -> Q_F(N) support restriction is
exactly the induced original geometric H0 map when transported
along the existing original S6 H0 equivalences. -/
theorem originalDoubleSupportedH0_last_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules)
    (x : TwoTermH0
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))) :
    commonCechTruncationH0 C (restrictQuot F.ι N)
      ((originalDoubleQuotientCechToLast C E F N).H0map x) =
    ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
      (originalDoubleSupportedQuotientToLast C E F N) 0
      (commonCechTruncationH0 C
        (originalDoubleSupportedQuotient C E F N) x) :=
  commonCechTruncationH0_naturality C
    (originalDoubleSupportedQuotientToLast C E F N) x

/-- The source S6 chain map of the original OTHER supported quotient
injection, with total quotient literally the same Q_{E,F}(N). -/
def originalDoubleSupportedCechFromOther
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N)))
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) :=
  commonCechTruncationMap C
    (originalOtherInnerSupportToDoubleQuotient C E F N hN)

/-- Same ORIGINAL S6-to-geometric H0 identification for the
opposite finite-flat supported filtration, not another
abstract determinant comparison. -/
theorem originalDoubleSupportedH0_other_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (commonCechTruncation C
      (restrictQuot F.ι (twistDown E.ι N)))) :
    commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N)
        ((originalDoubleSupportedCechFromOther C E F N hN).H0map x) =
      ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
        (originalOtherInnerSupportToDoubleQuotient C E F N hN) 0
        (commonCechTruncationH0 C
          (restrictQuot F.ι (twistDown E.ι N)) x) :=
  commonCechTruncationH0_naturality C
    (originalOtherInnerSupportToDoubleQuotient C E F N hN) x

/-- Same original H0 naturality for the OTHER projection,
through the previously constructed original total quotient
order-swap and its actual geometric supported restriction. -/
theorem originalDoubleSupportedH0_first_naturality
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))) :
    commonCechTruncationH0 C (restrictQuot E.ι N)
      ((originalDoubleQuotientCechToFirst C E F N hN).H0map x) =
    ArithCoh.TwistGeneration.cohomologyLinearMap (baseHom C.f)
      (originalDoubleSupportedQuotientToFirst C E F N hN) 0
      (commonCechTruncationH0 C
        (originalDoubleSupportedQuotient C E F N) x) :=
  commonCechTruncationH0_naturality C
    (originalDoubleSupportedQuotientToFirst C E F N hN) x

end ArithCoh.DRR.Divisor
