module

public import RequestProject.DRR.Divisor.NativeCartierH0DeterminantCore
public import RequestProject.DRR.Divisor.OriginalTotalSupportedH0DeterminantCore
public import RequestProject.DRR.InsertionMaps.DeterminantDataPullbackCore
public import RequestProject.DRR.InsertionMaps.ExactRowDeterminantCore

/-! Existing actual E/F supported determinant receiver, with original native
support data and checked literal closed-immersion H0 transport. F/E remains separate. -/
@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps
open scoped TensorProduct
namespace ArithCoh.DRR.Divisor
variable {K : Type} [Field K] [NumberField K]

/-- The original E-supported H0 integral determinant is the
already-constructed ACTUAL divisor H0 data, pulled back
along the actual closed-immersion cohomology equivalence. -/
def originalInnerSupportedH0DetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom C.f)
        (restrictQuot E.ι (twistDown F.ι N)) 0) :=
  (curveAcyclicQuotientData C E (twistDown F.ι N)
    (hN := locallyRankOne_twistDown F.ι N F.cartier hN)).pullback
      (originalRestrictQuotH0LinearEquiv C E (twistDown F.ι N))

/-- The original last F-supported H0 determinant data, normalized
against the same previously existing finite-flat divisor line. -/
def originalOuterSupportedH0DetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom C.f) (restrictQuot F.ι N) 0) :=
  (curveAcyclicQuotientData C F N (hN := hN)).pullback
    (originalRestrictQuotH0LinearEquiv C F N)

/-- No extra scalar/lattice was selected for the inner quotient:
the pulled-back integral lattice IS the old original divisor lattice. -/
@[simp] theorem originalInnerSupportedH0DetData_lattice
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalInnerSupportedH0DetData C E F N hN).lattice =
      (curveAcyclicQuotientData C E (twistDown F.ι N)
        (hN := locallyRankOne_twistDown F.ι N F.cartier hN)).lattice := rfl

/-- Same original lattice normalization for the outer quotient. -/
@[simp] theorem originalOuterSupportedH0DetData_lattice
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalOuterSupportedH0DetData C E F N hN).lattice =
      (curveAcyclicQuotientData C F N (hN := hN)).lattice := rfl

/-- Original E-before-F global supported H0 row determinant:
an actual integral equivalence obtained by splitting the
already-proved genuine exact cohomology row, with the
SAME existing finite-flat quotient lattices as arithmeticInsertion. -/
def originalSupportedH0DeterminantEF
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalInnerSupportedH0DetData C E F N hN).lattice ⊗[𝓞 K]
        (originalOuterSupportedH0DetData C E F N hN).lattice) ≃ₗ[𝓞 K]
      (originalDoubleSupportedH0DetData C E F N hN).lattice := by
  haveI := originalOuterSupportedH0_projective C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  exact rowDeterminantMap
    (originalInnerSupportedH0DetData C E F N hN)
    (originalDoubleSupportedH0DetData C E F N hN)
    (originalOuterSupportedH0DetData C E F N hN)
    row row.chooseSection


end ArithCoh.DRR.Divisor
