module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedBothH0Rows
public import RequestProject.DRR.Divisor.CurveAcyclicInsertionMaps
public import RequestProject.DRR.InsertionMaps.ExactRow

/-!
# Genuine integral determinant exchange of BOTH global supported H0 filtrations

We now have two actual O_K-linear short exact H0 rows with LITERALLY
the SAME finite-projective middle module H0(X,Q_{E,F}(N)):

  0 → H0(Q_E(N(-F))) → H0(Q_{E,F}(N)) → H0(Q_F(N)) → 0
  0 → H0(Q_F(N(-E))) → H0(Q_{E,F}(N)) → H0(Q_E(N)) → 0.

All row maps are induced by original supported Cartier SHEAF morphisms.
Both endpoint H0 modules are genuine finite-projective modules over
O_K, proved using original finite-flat divisor geometry.

This module constructs the integral determinant data for the FOUR
actual geometric supported endpoint H0 modules by PULLING BACK the
repo's existing `curveAcyclicQuotientData` along the ORIGINAL
`restrictQuot_linearEquiv` closed immersion cohomology transport.
Their determinant lattices are therefore LITERALLY the same as
the already-constructed finite-flat original divisor lattices,
not newly chosen comparison classes or units.

The COMMON middle determinant data is the same
`originalDoubleSupportedH0DetData` of the unchanged total quotient.
Using the previously proved original `ExactRow` construction,
projective quotient splitting, and `rowDeterminantMap`, we construct
an ACTUAL O_K-linear determinant isomorphism for EACH original row.
Their ratio is an integral linear equivalence between the two
supported orderings; it is relative to original rows and is
NOT an arbitrary scalar.

Mathematical scope: this is the geometric H0 determinant quotient
EXCHANGE, still SOURCE-ONLY / UNCOMPILED. The Koszul sign of the
FULL GRADED two-term determinant, its compatibility with both
original S6 `arithmeticTwoStageInsertion` maps and the
full canonical integral CUBE/VAR are not implied and remain open.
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
      (restrictQuot_linearEquiv E.ι C.f (twistDown F.ι N) 0)

/-- The original last F-supported H0 determinant data, normalized
against the same previously existing finite-flat divisor line. -/
def originalOuterSupportedH0DetData
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    IntegralDeterminantData (𝓞 K) K
      (HR (baseHom C.f) (restrictQuot F.ι N) 0) :=
  (curveAcyclicQuotientData C F N (hN := hN)).pullback
    (restrictQuot_linearEquiv F.ι C.f N 0)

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

/-- Original F-before-E supported H0 row determinant, with the
IDENTICAL middle total quotient data and genuine opposite
finite-flat supported endpoints. -/
def originalSupportedH0DeterminantFE
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalInnerSupportedH0DetData C F E N hN).lattice ⊗[𝓞 K]
        (originalOuterSupportedH0DetData C F E N hN).lattice) ≃ₗ[𝓞 K]
      (originalDoubleSupportedH0DetData C E F N hN).lattice := by
  haveI := originalOuterSupportedH0_projective C F E N hN
  let row := originalDoubleOtherSupportedH0Row C E F N hN
  exact rowDeterminantMap
    (originalInnerSupportedH0DetData C F E N hN)
    (originalDoubleSupportedH0DetData C E F N hN)
    (originalOuterSupportedH0DetData C F E N hN)
    row row.chooseSection

/-- The actual original integral supported-quotient H0 determinant
EXCHANGE between both orders, constructed through the SAME
global geometric total quotient determinant and two real
short exact rows. This is not an assumed CUBE scalar. -/
def originalSupportedH0DeterminantExchange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    ((originalInnerSupportedH0DetData C E F N hN).lattice ⊗[𝓞 K]
        (originalOuterSupportedH0DetData C E F N hN).lattice) ≃ₗ[𝓞 K]
      ((originalInnerSupportedH0DetData C F E N hN).lattice ⊗[𝓞 K]
        (originalOuterSupportedH0DetData C F E N hN).lattice) :=
  (originalSupportedH0DeterminantEF C E F N hN).trans
    (originalSupportedH0DeterminantFE C E F N hN).symm

/-- The two ORIGINAL supported H0 determinant routes to the identical
total quotient lattice agree after the actual exchange isomorphism.
Equality is on the full integral tensor products, not just classes. -/
theorem originalSupportedH0DeterminantExchange_triangle
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalSupportedH0DeterminantExchange C E F N hN).trans
      (originalSupportedH0DeterminantFE C E F N hN) =
        originalSupportedH0DeterminantEF C E F N hN := by
  apply LinearEquiv.ext
  intro x
  change
    (originalSupportedH0DeterminantFE C E F N hN)
      ((originalSupportedH0DeterminantFE C E F N hN).symm
        ((originalSupportedH0DeterminantEF C E F N hN) x)) =
    (originalSupportedH0DeterminantEF C E F N hN) x
  exact LinearEquiv.apply_symm_apply _ _

end ArithCoh.DRR.Divisor
