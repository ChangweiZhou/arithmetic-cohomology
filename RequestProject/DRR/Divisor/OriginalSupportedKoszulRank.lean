module

public import RequestProject.DRR.Divisor.OriginalSupportedH0DeterminantExchange
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6ModelDeterminant
public import RequestProject.DRR.InsertionMaps.ExtensionDeterminant

/-!
# The actual geometric quotient ranks fix the degree-one Koszul ledger

The published `ExtensionModel.compatibleInsertion_coordinate`
computes the genuine nonacyclic integral insertion scalar as a
degree-zero row determinant times

    (-1) ^ (rank(kernel finite-model degree-one) * rank(quotient H0)).

The first compatible finite extension model has EXACTLY THE SAME
degree-one finite projective term as the original kernel model:
see `ExtensionModel.finiteSequence`, where `finiteRow1` is
the IDENTITY on `M.P1` and has a zero quotient. Thus, when
two original finite-flat supported quotient insertions are
composed in an original compatible extension tower, their
two degree-one Koszul factors have a common first rank r.

The original E/F and F/E GLOBAL supported H0 exact rows have
the SAME total geometric quotient H0 module and ACTUAL
finite-flat determinant data. Hence both rows give
   rank Q_E(N(-F)) + rank Q_F(N) = rank Q_total,
   rank Q_F(N(-E)) + rank Q_E(N) = rank Q_total.

We prove these equalities from the ACTUAL original
`ExactRow.chooseSection` and `rowRankEquality`;
the quotient ranks are NOT supplied by a desired CUBE
identity or computed only over an arbitrary generic fibre.

The scalar consequence is that the degree-one contributions
of the two compatible insertions equal the SAME total
   (-1)^(r * rank Q_total)
in either E/F or F/E order. Therefore the remaining genuinely
graded order-change sign cannot be blamed on a mismatch of
the degree-one insertion convention; it must be treated in
the permutation of the original supported determinant factors
and the actual original S6 model-comparison triangles.

This IS NOT YET the full `arithmeticTwoStageInsertion`
equality: chosen independently normalized finite models
of intermediate N(-E) and N(-F) still require the genuine
cone/extension comparisons and the two raw-Čech quotient
filtrations must be strictified on finite-projective models.
No Lean compilation or axiom audit performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- Geometrically determined original E/F quotient ranks add
to the exact SAME original total-supported H0 determinant rank. -/
theorem originalSupportedH0RankEF
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalInnerSupportedH0DetData C E F N hN).rank +
      (originalOuterSupportedH0DetData C E F N hN).rank =
      (originalDoubleSupportedH0DetData C E F N hN).rank := by
  haveI := originalOuterSupportedH0_projective C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  exact rowRankEquality
    (originalInnerSupportedH0DetData C E F N hN)
    (originalDoubleSupportedH0DetData C E F N hN)
    (originalOuterSupportedH0DetData C E F N hN)
    row row.chooseSection

/-- Rank equality in the opposite F/E order, for the
SAME total geometric quotient module and determinant data. -/
theorem originalSupportedH0RankFE
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalInnerSupportedH0DetData C F E N hN).rank +
      (originalOuterSupportedH0DetData C F E N hN).rank =
      (originalDoubleSupportedH0DetData C E F N hN).rank := by
  haveI := originalOuterSupportedH0_projective C F E N hN
  let row := originalDoubleOtherSupportedH0Row C E F N hN
  exact rowRankEquality
    (originalInnerSupportedH0DetData C F E N hN)
    (originalDoubleSupportedH0DetData C E F N hN)
    (originalOuterSupportedH0DetData C F E N hN)
    row row.chooseSection

/-- For ANY common original finite-model degree-one rank r,
the E/F compatible-extension insertion signs combine to one
total supported-quotient sign. This is a genuine equality in
the original fraction field K, not just mod-two bookkeeping. -/
theorem originalSupportedKoszulEF
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : ℕ) :
    (-1 : K) ^ (r * (originalInnerSupportedH0DetData C E F N hN).rank) *
      (-1 : K) ^ (r * (originalOuterSupportedH0DetData C E F N hN).rank) =
      (-1 : K) ^ (r * (originalDoubleSupportedH0DetData C E F N hN).rank) := by
  rw [← pow_add, ← Nat.mul_add,
    originalSupportedH0RankEF C E F N hN]

/-- The F/E order has the EXACT SAME original total quotient degree-one
insertion sign, without assuming the final determinant CUBE. -/
theorem originalSupportedKoszulFE
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : ℕ) :
    (-1 : K) ^ (r * (originalInnerSupportedH0DetData C F E N hN).rank) *
      (-1 : K) ^ (r * (originalOuterSupportedH0DetData C F E N hN).rank) =
      (-1 : K) ^ (r * (originalDoubleSupportedH0DetData C E F N hN).rank) := by
  rw [← pow_add, ← Nat.mul_add,
    originalSupportedH0RankFE C E F N hN]

/-- The two original insertion orders therefore have the SAME
degree-one correction in any compatible extension tower which
retains the common original kernel-model P1 rank r. The actual
quotient-factor permutation and independent S6 normalization
remain to be compared separately. -/
theorem originalSupportedKoszulOrderAgreement
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (r : ℕ) :
    (-1 : K) ^ (r * (originalInnerSupportedH0DetData C E F N hN).rank) *
      (-1 : K) ^ (r * (originalOuterSupportedH0DetData C E F N hN).rank) =
    (-1 : K) ^ (r * (originalInnerSupportedH0DetData C F E N hN).rank) *
      (-1 : K) ^ (r * (originalOuterSupportedH0DetData C F E N hN).rank) := by
  rw [originalSupportedKoszulEF C E F N hN r,
    originalSupportedKoszulFE C E F N hN r]

end ArithCoh.DRR.Divisor
