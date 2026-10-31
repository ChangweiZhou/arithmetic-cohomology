module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedBothShortExact
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0Projective
public import RequestProject.DRR.Divisor.CurveInsertionSequence
public import RequestProject.DRR.InsertionMaps.ProjectiveCechExact

/-!
# The TWO ORIGINAL global Cartier-supported filtrations as exact S6 complexes

Round 21 constructed the ORIGINAL geometric short exact sequences

  0 -> Q_E(N(-F)) -> Q_{E,F}(N) -> Q_F(N) -> 0
  0 -> Q_F(N(-E)) -> Q_{E,F}(N) -> Q_E(N) -> 0,

with precisely the SAME global middle sheaf Q_{E,F}(N).

A mere sequence of sheaf maps is not an exact sequence of the original
S6 two-term Čech models. We produce BOTH `ExactTwoTerm` diagrams
by reusing the genuine `ProjectiveCech.smartExact` theorem:
- push the original short exact sequence into the FIXED original
  projective embedding C.embedding (closed immersion);
- its FIRST term is the original finite-flat E- (or F-)supported
  quotient, proved quasicoherent by the original geometric
  `curveInsertionQuotient_isQuasicoherent`;
- H^2 of this FIRST term vanishes since the supporting divisor is
  finite/affine, by original `restrictQuot_H_subsingleton` and
  `arithmeticCurve_sheafH_linearEquiv`.

No ambient H^1 vanishing, false affine R-finiteness, fresh Čech
complex, or freely supplied exactness is assumed. The resulting
smart-truncation maps are the SAME original
`commonCechTruncationMap` of the geometric inclusion and quotient.
Their degree-one cycle exactness is NOT deduced from H0 exactness:
it comes from `ProjectiveCech.smartExact` and the ACTUAL H2 input.

This is the missing *degreewise exact S6 source* for the graded
determinant filtration. Further work: produce the common
3-by-3 filtration squares and their normalized finite-projective
models, then apply `canonicalInsertionMap_filtration` to prove the
actual Koszul-signed nonacyclic two-stage insertion equality.

Source candidates ONLY; NO Lean compilation, kernel audit or CI run.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.ClosedImmersion ArithCoh.Projective ArithCoh.PNCoh
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The exact original E/F supported sheaf filtration pushed through the
ORIGINAL fixed embedding, without changing any original quotient object. -/
def originalDoubleSupportedAmbientSheafSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex (space (𝓞 K) C.dimension).Modules :=
  (originalDoubleSupportedShortComplex C E F N hN).map
    (Scheme.Modules.pushforward C.embedding)

/-- Its exactness is preserved by the original closed-immersion
pushforward, exactly as for a ONE-divisor `curveInsertionExact`. -/
theorem originalDoubleSupportedAmbientShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleSupportedAmbientSheafSequence C E F N hN).ShortExact := by
  haveI := C.closed
  exact closedImmersion_pushforward_shortExact C.embedding _
    (originalDoubleSupportedShortExact C E F N hN)

/-- The first supported sheaf is quasicoherent on the SAME projective
Čech cover, using the ALREADY-PROVED original divisor geometry. -/
theorem originalDoubleSupportedFirst_isQuasicoherent
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalDoubleSupportedAmbientSheafSequence C E F N hN).X₁).IsQuasicoherent := by
  change ((curveInsertionSheafSequence C E
    (twistDown F.ι N)).X₃).IsQuasicoherent
  exact curveInsertionQuotient_isQuasicoherent C E
    (twistDown F.ι N)
    (locallyRankOne_twistDown F.ι N F.cartier hN)

/-- The true finite-flat E-supported FIRST sheaf has H2=0
on the original arithmetic base, so the smart Čech cycle row
has no obstruction. -/
theorem originalDoubleSupportedFirst_H2_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (pnBase (𝓞 K) C.dimension)
      (originalDoubleSupportedAmbientSheafSequence C E F N hN).X₁ 2) := by
  let hNF := locallyRankOne_twistDown F.ι N F.cartier hN
  haveI : Subsingleton
      (HR (baseHom C.f) (restrictQuot E.ι (twistDown F.ι N)) 2) :=
    E.restrictQuot_H_subsingleton (twistDown F.ι N) hNF 2 (by decide)
  change Subsingleton
    (HR (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (restrictQuot E.ι (twistDown F.ι N))) 2)
  exact (arithmeticCurve_sheafH_linearEquiv C _ 2).toEquiv.subsingleton

/-- The ACTUAL smart-truncation E/F supported filtration is
`ExactTwoTerm` on BOTH degree-zero and degree-one original
Čech modules, including the original untruncated H1 information.
Not an exactness interface supplied as an input. -/
def originalDoubleSupportedS6Exact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N)))
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
      (commonCechTruncation C (restrictQuot F.ι N)) := by
  let S := originalDoubleSupportedAmbientSheafSequence C E F N hN
  haveI : S.X₁.IsQuasicoherent :=
    originalDoubleSupportedFirst_isQuasicoherent C E F N hN
  haveI : Subsingleton (HR (pnBase (𝓞 K) C.dimension) S.X₁ 2) :=
    originalDoubleSupportedFirst_H2_subsingleton C E F N hN
  exact ProjectiveCech.smartExact S
    (originalDoubleSupportedAmbientShortExact C E F N hN)

/-- The first exact S6 row is literally the original E-supported
sheaf inclusion on the unchanged Čech complex. -/
theorem originalDoubleSupportedS6Exact_injection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientInjection
      (originalDoubleSupportedS6Exact C E F N hN) =
      commonCechTruncationMap C
        (originalInnerSupportToDoubleQuotient C E F N hN) := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

/-- Its second exact S6 row is literally the original F-supported
restriction from the common global double quotient. -/
theorem originalDoubleSupportedS6Exact_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientProjection
      (originalDoubleSupportedS6Exact C E F N hN) =
      commonCechTruncationMap C
        (originalDoubleSupportedQuotientToLast C E F N) := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

/-- The OTHER original F/E supported sheaf filtration, pushed through
the SAME original embedding and with the SAME total quotient middle. -/
def originalDoubleOtherSupportedAmbientSheafSequence
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ShortComplex (space (𝓞 K) C.dimension).Modules :=
  (originalDoubleSupportedOtherShortComplex C E F N hN).map
    (Scheme.Modules.pushforward C.embedding)

/-- Actual closed-immersion pushforward retains the opposite support
ShortExact, no new assumed exactness. -/
theorem originalDoubleOtherSupportedAmbientShortExact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleOtherSupportedAmbientSheafSequence C E F N hN).ShortExact := by
  haveI := C.closed
  exact closedImmersion_pushforward_shortExact C.embedding _
    (originalDoubleSupportedOtherShortExact C E F N hN)

/-- Original F-supported first quotient is quasicoherent by the
one-divisor geometric quotient theorem, with coefficient N(-E). -/
theorem originalDoubleOtherSupportedFirst_isQuasicoherent
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalDoubleOtherSupportedAmbientSheafSequence C E F N hN).X₁).IsQuasicoherent := by
  change ((curveInsertionSheafSequence C F
    (twistDown E.ι N)).X₃).IsQuasicoherent
  exact curveInsertionQuotient_isQuasicoherent C F
    (twistDown E.ι N)
    (locallyRankOne_twistDown E.ι N E.cartier hN)

/-- Actual finite-flat F-supported first quotient has H2=0. -/
theorem originalDoubleOtherSupportedFirst_H2_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton (HR (pnBase (𝓞 K) C.dimension)
      (originalDoubleOtherSupportedAmbientSheafSequence C E F N hN).X₁ 2) := by
  let hNE := locallyRankOne_twistDown E.ι N E.cartier hN
  haveI : Subsingleton
      (HR (baseHom C.f) (restrictQuot F.ι (twistDown E.ι N)) 2) :=
    F.restrictQuot_H_subsingleton (twistDown E.ι N) hNE 2 (by decide)
  change Subsingleton
    (HR (pnBase (𝓞 K) C.dimension)
      ((Scheme.Modules.pushforward C.embedding).obj
        (restrictQuot F.ι (twistDown E.ι N))) 2)
  exact (arithmeticCurve_sheafH_linearEquiv C _ 2).toEquiv.subsingleton

/-- BOTH supported quotient filtration orders are exact on the SAME
S6 total-quotient middle two-term complex, including DEGREE ONE. -/
def originalDoubleOtherSupportedS6Exact
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExactTwoTerm
      (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N)))
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N))
      (commonCechTruncation C (restrictQuot E.ι N)) := by
  let S := originalDoubleOtherSupportedAmbientSheafSequence C E F N hN
  haveI : S.X₁.IsQuasicoherent :=
    originalDoubleOtherSupportedFirst_isQuasicoherent C E F N hN
  haveI : Subsingleton (HR (pnBase (𝓞 K) C.dimension) S.X₁ 2) :=
    originalDoubleOtherSupportedFirst_H2_subsingleton C E F N hN
  exact ProjectiveCech.smartExact S
    (originalDoubleOtherSupportedAmbientShortExact C E F N hN)

/-- Opposite S6 quotient-row inclusion is the original F-support map
and not a map reconstructed from cohomology determinant data. -/
theorem originalDoubleOtherSupportedS6Exact_injection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientInjection
      (originalDoubleOtherSupportedS6Exact C E F N hN) =
      commonCechTruncationMap C
        (originalOtherInnerSupportToDoubleQuotient C E F N hN) := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

/-- Opposite S6 quotient-row projection is the actual E-support
restriction from the same total quotient. -/
theorem originalDoubleOtherSupportedS6Exact_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ExtensionModel.ambientProjection
      (originalDoubleOtherSupportedS6Exact C E F N hN) =
      commonCechTruncationMap C
        (originalDoubleSupportedQuotientToFirst C E F N hN) := by
  apply TwoTermHom.ext'
  · rfl
  · rfl

end ArithCoh.DRR.Divisor
