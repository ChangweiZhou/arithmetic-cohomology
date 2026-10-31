module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Exact
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedS6Determinant
public import RequestProject.DRR.InsertionMaps.ExtensionModelQuasiIso
public import RequestProject.BaseLinear.OKModel

/-!
# The ORIGINAL common Cartier supported S6 quotient has no degree-one H1

The newly constructed `OriginalDoubleSupportedS6Exact` provides TWO actual
degreewise exact short sequences of the UNCHANGED original two-term
ambient S6 Cech complexes, both with the same middle quotient complex.

A pure statement about sheaf H1(Q_total) cannot be silently substituted
for vanishing of the cohomology of the actual S6 smart-truncation when
Q_total is not itself known locally rank one. Instead we use the genuine
`ExactTwoTerm` ROWS, not a Cech-to-sheaf equivalence for an unsupported
non-line-bundle coefficient.

The generic lemma below proves that the MIDDLE degree-one coker of a
degreewise short exact two-term sequence is ZERO when both end
degree-one cokernels vanish, by an explicit element chase retaining
the whole integral cokernel. It uses the existing genuine
`AcyclicModel.surjective_of_H1_subsingleton`; no rank-only argument.

The original E- and F-supported S6 end complexes already have H1=0
from the exact finite-flat divisor geometry. Therefore the ACTUAL
common S6 total quotient H1=0, independently of H1(N) or H1(N(-E)).

Combined with the previously proved finite-projective total S6 H0,
this yields the existing general `exists_finiteProjectiveModel`
for the ACTUAL original quotient complex. No new fake chart
projectivity, chosen rational scalar or split cohomology is assumed.

Source-only theorem candidates, no Lean compile or axiom execution.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.InsertionMaps

variable {R : Type*} [CommRing R]
  {A0 A1 B0 B1 C0 C1 : Type*}
  [AddCommGroup A0] [Module R A0]
  [AddCommGroup A1] [Module R A1]
  [AddCommGroup B0] [Module R B0]
  [AddCommGroup B1] [Module R B1]
  [AddCommGroup C0] [Module R C0]
  [AddCommGroup C1] [Module R C1]
  {dA : A0 →ₗ[R] A1}
  {dB : B0 →ₗ[R] B1}
  {dC : C0 →ₗ[R] C1}

/-- Actual exact termwise two-term complexes: H1 of both original
ends being zero forces H1 of the SAME middle complex to vanish.
The proof retains degree-one torsion in the original quotient
until the endpoint hypotheses force its disappearance. -/
theorem exactTwoTerm_middleH1_subsingleton
    (E : ExactTwoTerm dA dB dC)
    [Subsingleton (TwoTermH1 dA)]
    [Subsingleton (TwoTermH1 dC)] :
    Subsingleton (TwoTermH1 dB) := by
  have hzero : ∀ z : TwoTermH1 dB, z = 0 := by
    intro z
    induction z using Submodule.Quotient.induction_on with
    | _ b1 =>
      obtain ⟨c0, hc0⟩ :=
        AcyclicModel.surjective_of_H1_subsingleton dC (E.row1.q b1)
      obtain ⟨b0, hb0⟩ := E.row0.surjective c0
      have hq : E.row1.q (b1 - dB b0) = 0 := by
        rw [map_sub]
        have hs := LinearMap.congr_fun E.square_q b0
        change E.row1.q (dB b0) = dC (E.row0.q b0) at hs
        rw [hs, hb0, hc0, sub_self]
      obtain ⟨a1, ha1⟩ := (E.row1.exact _).mp hq
      obtain ⟨a0, ha0⟩ :=
        AcyclicModel.surjective_of_H1_subsingleton dA a1
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨b0 + E.row0.i a0, ?_⟩
      rw [map_add]
      have hi := LinearMap.congr_fun E.square_i a0
      change E.row1.i (dA a0) = dB (E.row0.i a0) at hi
      rw [← hi, ha0, ha1]
      abel
  exact ⟨fun x y => (hzero x).trans (hzero y).symm⟩

end ArithCoh.DRR.InsertionMaps

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The ACTUAL original total-quotient S6 H1 vanishes. The proof
uses the newly constructed genuine exact S6 E/F filtration
rather than claiming a nonexistent `LocallyRankOne Q_total`. -/
theorem originalDoubleSupportedS6H1_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton
      (TwoTermH1
        (commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) := by
  haveI : Subsingleton
      (TwoTermH1 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N)))) :=
    curveInsertionQuotientH1_subsingleton C E (twistDown F.ι N)
      (locallyRankOne_twistDown F.ι N F.cartier hN)
  haveI : Subsingleton
      (TwoTermH1 (commonCechTruncation C (restrictQuot F.ι N))) :=
    curveInsertionQuotientH1_subsingleton C F N hN
  exact exactTwoTerm_middleH1_subsingleton
    (originalDoubleSupportedS6Exact C E F N hN)

/-- The same ORIGINAL S6 total quotient H1 statement follows from
the OPPOSITE F/E filtration, confirming no additional
one-order condition is required. -/
theorem originalDoubleOtherSupportedS6H1_subsingleton
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    Subsingleton
      (TwoTermH1
        (commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) := by
  haveI : Subsingleton
      (TwoTermH1 (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N)))) :=
    curveInsertionQuotientH1_subsingleton C F (twistDown E.ι N)
      (locallyRankOne_twistDown E.ι N E.cartier hN)
  haveI : Subsingleton
      (TwoTermH1 (commonCechTruncation C (restrictQuot E.ι N))) :=
    curveInsertionQuotientH1_subsingleton C E N hN
  exact exactTwoTerm_middleH1_subsingleton
    (originalDoubleOtherSupportedS6Exact C E F N hN)

end ArithCoh.DRR.Divisor
