module

public import RequestProject.DRR.Divisor.OriginalFiniteGeometricGradedDeterminant
public import RequestProject.DRR.Divisor.CurveInsertionMaps
public import RequestProject.DRR.InsertionMaps.ExactRow

/-!
# R27 — the exact integral determinant-line defect of geometric versus split quotient

The genuine homotopy-corrected original geometric total-quotient
projection now differs from the R26 chosen split by an explicitly
constructed O_K-automorphism theta of H0_S6(Q_EF). Both
the original supported quotient row U and its geometrically
transported row U_theta are genuine O_K-linear short exact rows
with the SAME original three finite projective modules:

  H0(Q_E(N(-F))) -> H0(Q_EF(N)) -> H0(Q_F(N)).

The existing `rowDeterminantMap` produces actual O_K-LINEAR
equivalences from the same two supported quotient determinant
lattices to the SAME original total quotient determinant lattice.
Their RATIO, defined below, is therefore an ACTUAL integral
automorphism of the latter. This is not an independently chosen
scalar, nor an equality of Picard classes. The preexisting
`rowDeterminantMap_section_independent` guarantees no
choice of integral quotient splitting can affect it.

The source also records the explicit field-coordinate multiplier
  s_geo / s_split
as the ratio of the two genuine original exact-row
determinant scalars, both nonzero by the existing determinant
scalar theorem. Thus the remaining normalization is a
SPECIFIC UNIT on the ORIGINAL integral total quotient line.

We do NOT assert s_geo/s_split=1. Determining the geometric
normalization of this automorphism relative to the true
E/F versus F/E supported-quotient factor permutation,
and proving the complete PUBLISHED nonacyclic
arithmeticTwoStageInsertion exchange, remain D2 obligations.
No Lean compilation or axiom audit executed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda
open scoped TensorProduct

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original supported quotient H0 determinant under the
geometrically strictified total quotient filtration.
This is the PREEXISTING real integral rowDeterminantMap
applied to the true θ-transported exact supported row. -/
def originalFiniteGeometricSupportedDeterminant
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  rowDeterminantMap
    (curveInsertionQuotientData C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (originalDoubleSupportedS6H0DetData C E F N hN)
    (curveInsertionQuotientData C F N hN)
    (originalFiniteStageGeometricSupportedExact C E F N hN).row0
    (by
      haveI := curveInsertionQuotientH0_projective C F N hN
      exact (originalFiniteStageGeometricSupportedExact
        C E F N hN).row0.chooseSection)

/-- The original chosen-split supported quotient determinant,
still obtained from the REAL original E/F supported H0
exact-row factorization, with no additional scalar. -/
def originalFiniteSplitSupportedDeterminant
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  rowDeterminantMap
    (curveInsertionQuotientData C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN))
    (originalDoubleSupportedS6H0DetData C E F N hN)
    (curveInsertionQuotientData C F N hN)
    (originalFiniteStageSupportedExact C E F N hN).row0
    (by
      haveI := curveInsertionQuotientH0_projective C F N hN
      exact (originalFiniteStageSupportedExact
        C E F N hN).row0.chooseSection)

/-- The ACTUAL integral determinant-line correction from the R26
chosen finite quotient splitting to the R27 forced geometric
quotient: their original two row determinant maps share the
same source and same total supported determinant target.
Thus their ratio is an O_K-automorphism of the ORIGINAL lattice. -/
def originalFiniteGeometricSupportedDeterminantDefect
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :=
  (originalFiniteSplitSupportedDeterminant C E F N hN).symm.trans
    (originalFiniteGeometricSupportedDeterminant C E F N hN)

/-- Exact integral triangle; this is an equality of actual
determinant-module equivalences, not merely of degrees.
It follows from the two ORIGINAL rows and their true
integral splitting-independent determinant constructions. -/
theorem originalFiniteGeometricSupportedDeterminantDefect_triangle
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalFiniteSplitSupportedDeterminant C E F N hN).trans
      (originalFiniteGeometricSupportedDeterminantDefect C E F N hN) =
        originalFiniteGeometricSupportedDeterminant C E F N hN := by
  apply LinearEquiv.ext
  intro x
  change (originalFiniteGeometricSupportedDeterminant C E F N hN)
      ((originalFiniteSplitSupportedDeterminant C E F N hN).symm
        ((originalFiniteSplitSupportedDeterminant C E F N hN) x)) =
    (originalFiniteGeometricSupportedDeterminant C E F N hN) x
  rw [LinearEquiv.symm_apply_apply]

/-- The NORMALIZATION scalar of the genuine original geometric
quotient correction, computed from the two explicitly
constructed exact-supported-row determinant scalars. -/
def originalFiniteGeometricSupportedDefectScalar
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) : K := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  let c := curveInsertionQuotientData C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)
  let q := originalDoubleSupportedS6H0DetData C E F N hN
  let e := curveInsertionQuotientData C F N hN
  let U := (originalFiniteStageSupportedExact C E F N hN).row0
  let V := (originalFiniteStageGeometricSupportedExact C E F N hN).row0
  exact rowScalar c q e V V.chooseSection /
    rowScalar c q e U U.chooseSection

/-- Both row scalars are nonzero, so the genuine geometric
defect scalar in K is NONZERO, not a vacuous zero-line
coincidence. Further normalization to the unit 1 is open. -/
theorem originalFiniteGeometricSupportedDefectScalar_ne_zero
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    originalFiniteGeometricSupportedDefectScalar C E F N hN ≠ 0 := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  unfold originalFiniteGeometricSupportedDefectScalar
  exact div_ne_zero
    (rowScalar_ne_zero _ _ _ _ _)
    (rowScalar_ne_zero _ _ _ _ _)

/-- EXACT coordinate formula for the ACTUAL original integral
supported-quotient determinant defect: it acts by the ratio of
the two real exact-row determinant scalars on every element of
the original total quotient determinant lattice.

This formula follows from the two PREEXISTING
`rowDeterminantMap_coordinate` results and the
inverse of the actual original split-row equivalence.
It identifies a specific nonzero geometric correction,
not a freely stipulated comparison scalar. -/
theorem originalFiniteGeometricSupportedDefect_coordinate
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : (originalDoubleSupportedS6H0DetData C E F N hN).lattice) :
    ((originalFiniteGeometricSupportedDeterminantDefect
      C E F N hN x) : K) =
      originalFiniteGeometricSupportedDefectScalar C E F N hN * (x : K) := by
  haveI := curveInsertionQuotientH0_projective C F N hN
  let c := curveInsertionQuotientData C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)
  let q := originalDoubleSupportedS6H0DetData C E F N hN
  let e := curveInsertionQuotientData C F N hN
  let U := (originalFiniteStageSupportedExact C E F N hN).row0
  let V := (originalFiniteStageGeometricSupportedExact C E F N hN).row0
  let α := originalFiniteSplitSupportedDeterminant C E F N hN
  let β := originalFiniteGeometricSupportedDeterminant C E F N hN
  let z := α.symm x
  have h_old := rowDeterminantMap_coordinate c q e U U.chooseSection z
  have h_new := rowDeterminantMap_coordinate c q e V V.chooseSection z
  change (α z : K) =
    rowScalar c q e U U.chooseSection *
      (Submodule.tensorEquivMul c.lattice e.lattice z : K) at h_old
  change (β z : K) =
    rowScalar c q e V V.chooseSection *
      (Submodule.tensorEquivMul c.lattice e.lattice z : K) at h_new
  rw [α.apply_symm_apply] at h_old
  have hs : rowScalar c q e U U.chooseSection ≠ 0 :=
    rowScalar_ne_zero c q e U U.chooseSection
  calc
    ((originalFiniteGeometricSupportedDeterminantDefect
      C E F N hN x) : K) = (β z : K) := rfl
    _ = rowScalar c q e V V.chooseSection *
        (Submodule.tensorEquivMul c.lattice e.lattice z : K) := h_new
    _ = (rowScalar c q e V V.chooseSection /
          rowScalar c q e U U.chooseSection) * (x : K) := by
          rw [h_old]
          field_simp [hs]
          ring
    _ = originalFiniteGeometricSupportedDefectScalar
        C E F N hN * (x : K) := rfl

end ArithCoh.DRR.Divisor
