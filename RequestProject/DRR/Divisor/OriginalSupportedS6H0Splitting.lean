module

public import RequestProject.DRR.Divisor.OriginalTwoOrderFiniteSupportedH0Diamond
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedBothH0Rows
public import RequestProject.DRR.Divisor.OriginalDoubleSupportedH0Projective

/-!
# The two ORIGINAL finite-flat supported H0 filtrations give explicit O_K splittings

The original global supported quotient sheaf Q_{E,F}(N) is now shared by
both real two-divisor insertions and BOTH of its original global H0 rows
are exact. The original finite-flat supported H0 quotient modules are
projective, so the existing `ExactRow.chooseSection` supplies an
INTEGRAL section. This does not require globally free sheaf sections.

Here we construct the corresponding ACTUAL O_K-linear S6 H0 equivalences

 H0_S6(Q_E(N(-F))) × H0_S6(Q_F(N)) ≃ H0_S6(Q_EF(N)),
 H0_S6(Q_F(N(-E))) × H0_S6(Q_E(N)) ≃ H0_S6(Q_EF(N)),

by transporting the original geometric `ExactRow.split` across the
PREEXISTING `commonCechTruncationH0` equivalences.

The first-factor injection and second-factor quotient are IDENTIFIED
with the original supported sheaf-induced S6 H0 maps. Thus these
product coordinates are a genuine finite-flat quotient FILTRATION,
not a free identification of unrelated generic vector spaces.

Their composite gives an explicit integral comparison between the
TWO product presentations of the SAME H0(Q_EF) module.

IMPORTANT: the actual chosen splittings are not canonical. The
already proved section-independent `rowDeterminantMap` supplies
the canonical determinant maps. This module does NOT assert that a
separately constructed finite tower's raw quotient projection equals
one of these splittings; that compatibility with the original finite
extension blocks remains a distinct D2 obligation.

Uncompiled Lean source candidate, no kernel/axiom audit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The original E-then-F supported S6 H0 filtration, split over the
ACTUAL arithmetic base O_K by projectivity of the F-supported quotient. -/
def originalSupportedS6H0SplitEF
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (TwoTermH0 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N))) ×
      TwoTermH0 (commonCechTruncation C (restrictQuot F.ι N))) ≃ₗ[𝓞 K]
      TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) := by
  haveI := originalOuterSupportedH0_projective C E F N hN
  let row := originalDoubleSupportedH0Row C E F N hN
  exact
    ((commonCechTruncationH0 C
        (restrictQuot E.ι (twistDown F.ι N))).prodCongr
      (commonCechTruncationH0 C (restrictQuot F.ι N))).trans
      ((row.split row.chooseSection).trans
        (commonCechTruncationH0 C
          (originalDoubleSupportedQuotient C E F N)).symm)

/-- The original F-then-E supported S6 H0 filtration, on the
SAME global total quotient object and the same original base. -/
def originalSupportedS6H0SplitFE
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (TwoTermH0 (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N))) ×
      TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) ≃ₗ[𝓞 K]
      TwoTermH0 (commonCechTruncation C
        (originalDoubleSupportedQuotient C E F N)) := by
  haveI := originalOuterSupportedH0_projective C F E N hN
  let row := originalDoubleOtherSupportedH0Row C E F N hN
  exact
    ((commonCechTruncationH0 C
        (restrictQuot F.ι (twistDown E.ι N))).prodCongr
      (commonCechTruncationH0 C (restrictQuot E.ι N))).trans
      ((row.split row.chooseSection).trans
        (commonCechTruncationH0 C
          (originalDoubleSupportedQuotient C E F N)).symm)

/-- BOTH authentic original supported filtrations yield an
integral product-to-product comparison, via one genuine
total-quotient S6 H0 object, with no invented middle line. -/
def originalSupportedS6H0ProductExchange
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (TwoTermH0 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N))) ×
      TwoTermH0 (commonCechTruncation C (restrictQuot F.ι N))) ≃ₗ[𝓞 K]
    (TwoTermH0 (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N))) ×
      TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :=
  (originalSupportedS6H0SplitEF C E F N hN).trans
    (originalSupportedS6H0SplitFE C E F N hN).symm

/-- The TWO original supported presentations land in the same
literal total quotient under the actual integral product exchange. -/
theorem originalSupportedS6H0ProductExchange_total
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) (z) :
    originalSupportedS6H0SplitFE C E F N hN
      (originalSupportedS6H0ProductExchange C E F N hN z) =
      originalSupportedS6H0SplitEF C E F N hN z := by
  unfold originalSupportedS6H0ProductExchange
  exact LinearEquiv.apply_symm_apply _ _

/-- The FIRST support of the E/F filtration is literally the
original geometric E-supported sheaf inclusion on S6 H0. -/
theorem originalSupportedS6H0SplitEF_first
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (e : TwoTermH0 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N)))) :
    originalSupportedS6H0SplitEF C E F N hN (e, 0) =
      (originalDoubleSupportedCechFromInner C E F N hN).H0map e := by
  apply (commonCechTruncationH0 C
    (originalDoubleSupportedQuotient C E F N)).injective
  have h := originalDoubleSupportedH0_inner_naturality C E F N hN e
  rw [originalDoubleSupportedH0Row_i C E F N hN] at h
  change
    (originalDoubleSupportedH0Row C E F N hN).i
      ((commonCechTruncationH0 C
        (restrictQuot E.ι (twistDown F.ι N))) e) =
    (commonCechTruncationH0 C
      (originalDoubleSupportedQuotient C E F N))
      ((originalDoubleSupportedCechFromInner C E F N hN).H0map e)
  simpa only [originalSupportedS6H0SplitEF,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply,
    ExactRow.split_apply, map_zero, add_zero] using h.symm

/-- The SECOND support of the E/F filtration is precisely the
original F-supported restriction of the total quotient on S6 H0. -/
theorem originalSupportedS6H0SplitEF_last
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (e : TwoTermH0 (commonCechTruncation C
        (restrictQuot E.ι (twistDown F.ι N))))
    (f : TwoTermH0 (commonCechTruncation C (restrictQuot F.ι N))) :
    (originalDoubleQuotientCechToLast C E F N).H0map
      (originalSupportedS6H0SplitEF C E F N hN (e, f)) = f := by
  apply (commonCechTruncationH0 C (restrictQuot F.ι N)).injective
  have h := originalDoubleSupportedH0_last_naturality C E F N
    (originalSupportedS6H0SplitEF C E F N hN (e, f))
  rw [originalDoubleSupportedH0Row_q C E F N hN] at h
  simpa only [originalSupportedS6H0SplitEF,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.apply_symm_apply,
    ExactRow.quotient_split] using h

/-- Same original geometric first-supported inclusion for the
F-before-E row. -/
theorem originalSupportedS6H0SplitFE_first
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (f : TwoTermH0 (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N)))) :
    originalSupportedS6H0SplitFE C E F N hN (f, 0) =
      (originalDoubleSupportedCechFromOther C E F N hN).H0map f := by
  apply (commonCechTruncationH0 C
    (originalDoubleSupportedQuotient C E F N)).injective
  have h := originalDoubleSupportedH0_other_naturality C E F N hN f
  rw [originalDoubleOtherSupportedH0Row_i C E F N hN] at h
  simpa only [originalSupportedS6H0SplitFE,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.symm_apply_apply,
    ExactRow.split_apply, map_zero, add_zero] using h.symm

/-- Same original geometric last-supported quotient for F/E,
with the unchanged total Q_EF. -/
theorem originalSupportedS6H0SplitFE_last
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (f : TwoTermH0 (commonCechTruncation C
        (restrictQuot F.ι (twistDown E.ι N))))
    (e : TwoTermH0 (commonCechTruncation C (restrictQuot E.ι N))) :
    (originalDoubleQuotientCechToFirst C E F N hN).H0map
      (originalSupportedS6H0SplitFE C E F N hN (f, e)) = e := by
  apply (commonCechTruncationH0 C (restrictQuot E.ι N)).injective
  have h := originalDoubleSupportedH0_first_naturality C E F N hN
    (originalSupportedS6H0SplitFE C E F N hN (f, e))
  rw [originalDoubleOtherSupportedH0Row_q C E F N hN] at h
  simpa only [originalSupportedS6H0SplitFE,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    LinearEquiv.apply_symm_apply,
    ExactRow.quotient_split] using h

end ArithCoh.DRR.Divisor
