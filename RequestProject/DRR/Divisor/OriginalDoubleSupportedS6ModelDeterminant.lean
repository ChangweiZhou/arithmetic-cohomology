module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6FiniteModel
public import RequestProject.DRR.Divisor.OriginalSupportedH0DeterminantExchange
public import RequestProject.DRR.AcyclicModel

/-!
# Normalized FULL S6 total-supported determinant against ORIGINAL geometric H0

The original common Cartier total quotient has now:
* the two ACTUAL supported `ExactTwoTerm` S6 sequences;
* its actual S6 H1 cokernel proven zero, by degree-one element chase,
  NOT by confusing it with the sheaf H1 of an arbitrary coefficient;
* finite-projective actual S6 H0 and a genuine finite-projective
  S6 model for the same original total quotient complex;
* one fixed integral geometric determinant lattice H0(Q_total).

The repo ALREADY proves
`AcyclicModel.modelToH0`: the normalized integral determinant
comparison from ANY finite two-term projective model of an H1-acyclic
ORIGINAL complex to its actual geometric H0 determinant data. It
uses the real `modelDeterminantComparison` (thus the full
degree-one cone and its sign) and the canonical concentration model.

We specialize THAT EXISTING map using the genuine original
`commonCechTruncationH0` equivalence. As a consequence, both
E/F and F/E geometric supported H0 quotient determinants can be
transported into the SAME finite two-term total-supported S6 model
without any free choice of a comparison scalar or suppression of
degree-one normalization.

This gives a normalized determinant diagram for the supported
TOTAL-quotient complex, together with actual model-change
independence. It is NOT YET the original ambient nonacyclic
`arithmeticTwoStageInsertion` equality, which still involves
the full H1 of N(-F)(-E), N(-F), N(-E), N and the graded
3-by-3 filtration/sign square. Do not conflate them.

All declarations remain UNCOMPILED source candidates.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ORIGINAL total supported S6 model's WHOLE two-term
determinant line maps into the genuine global geometric
H0(Q_total) determinant line. The comparison includes the
original normalized degree-one cone transport and is formed
without assuming the total quotient sheaf is locally rank one. -/
def originalDoubleSupportedS6ModelToH0
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    LambdaLine p0.lattice p1.lattice ≃ₗ[𝓞 K]
      (originalDoubleSupportedH0DetData C E F N hN).lattice := by
  haveI := originalDoubleSupportedH0_finite C E F N hN
  haveI := originalDoubleSupportedH0_projective C E F N hN
  haveI := originalDoubleSupportedS6H1_subsingleton C E F N hN
  exact AcyclicModel.modelToH0 M
    (commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N)).symm
    p0 p1 (originalDoubleSupportedH0DetData C E F N hN)

/-- The original normalized total-quotient S6 determinant comparison
is INDEPENDENT of the chosen compatible finite projective model.
All graded degree-one cone normalizations are those of the already
proved `AcyclicModel.modelToH0_modelChange`. -/
theorem originalDoubleSupportedS6ModelToH0_modelChange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M T : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1)
    (t0 : IntegralDeterminantData (𝓞 K) K T.P0)
    (t1 : IntegralDeterminantData (𝓞 K) K T.P1) :
    (modelDeterminantComparison M T p0 p1 t0 t1).trans
      (originalDoubleSupportedS6ModelToH0 C E F N hN T t0 t1) =
    originalDoubleSupportedS6ModelToH0 C E F N hN M p0 p1 := by
  haveI := originalDoubleSupportedH0_finite C E F N hN
  haveI := originalDoubleSupportedH0_projective C E F N hN
  haveI := originalDoubleSupportedS6H1_subsingleton C E F N hN
  exact AcyclicModel.modelToH0_modelChange M
    (commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N)).symm
    p0 p1 (originalDoubleSupportedH0DetData C E F N hN) T t0 t1

/-- Actual original E/F supported H0 determinant row, attached to
ANY original total S6 finite model via the normalized two-term
cone comparison. Unlike a naked H0 map, this remembers degree-one
normalization of the S6 total-quotient model. -/
def originalSupportedS6QuotientDetEF
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    ((originalInnerSupportedH0DetData C E F N hN).lattice ⊗[𝓞 K]
      (originalOuterSupportedH0DetData C E F N hN).lattice) ≃ₗ[𝓞 K]
      LambdaLine p0.lattice p1.lattice :=
  (originalSupportedH0DeterminantEF C E F N hN).trans
    (originalDoubleSupportedS6ModelToH0 C E F N hN M p0 p1).symm

/-- Opposite F/E supported quotient determinant attached to the
SAME original total S6 two-term model (and same target line). -/
def originalSupportedS6QuotientDetFE
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    ((originalInnerSupportedH0DetData C F E N hN).lattice ⊗[𝓞 K]
      (originalOuterSupportedH0DetData C F E N hN).lattice) ≃ₗ[𝓞 K]
      LambdaLine p0.lattice p1.lattice :=
  (originalSupportedH0DeterminantFE C E F N hN).trans
    (originalDoubleSupportedS6ModelToH0 C E F N hN M p0 p1).symm

/-- SAME supported quotient exchange regardless of the particular
finite model for the total-quotient S6 complex. The actual
normalized degree-one cone comparison cancels by composition.
This is a concrete diagram equality of original integral
lattice maps, not an axiom or class-level CUBE assertion. -/
theorem originalSupportedS6QuotientExchange_triangle
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (M : FiniteProjectiveModel (𝓞 K)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)))
    (p0 : IntegralDeterminantData (𝓞 K) K M.P0)
    (p1 : IntegralDeterminantData (𝓞 K) K M.P1) :
    (originalSupportedH0DeterminantExchange C E F N hN).trans
      (originalSupportedS6QuotientDetFE C E F N hN M p0 p1) =
    originalSupportedS6QuotientDetEF C E F N hN M p0 p1 := by
  unfold originalSupportedS6QuotientDetEF
    originalSupportedS6QuotientDetFE
  rw [← LinearEquiv.trans_assoc,
    originalSupportedH0DeterminantExchange_triangle]

end ArithCoh.DRR.Divisor
