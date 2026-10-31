module

public import RequestProject.DRR.Divisor.OriginalDoubleSupportedCech
public import RequestProject.DRR.Divisor.OriginalFiniteTotalQuotientProjection

/-!
# DRR R28: the original E/F double quotient swap on EXACT S6 H0

Before comparing the R27 finite quotient correction automorphisms
theta_EF and theta_FE, the geometric order-swap must be attached
to the SAME original S6 total-supported quotient H0 modules.

Round 20 constructed the REAL sheaf cokernel order-swap
  Q_EF(N) ≅ Q_FE(N),
with exact compatibility over the identity of the original N.
Its genuine original fixed-Cech map and the original quotient
projection commute BEFORE taking cohomology.

This module produces:
1. The REAL O_K-linear equivalence H0_S6(Q_EF) ≃ H0_S6(Q_FE),
   from `commonCechTruncationMap_isQuasiIso`, not an abstract
   equivalence or a freely selected determinant scalar.
2. An equality of ORIGINAL S6 H0 projection maps, induced
   by `originalDoubleQuotientCechSwap_projection`.
3. The corresponding map between concentrated ORIGINAL
   total-supported quotient two-term complexes used in
   the true finite `ExtensionModel.finiteProjection`.
4. The exact naturality square relating this concentrated
   map to the genuine original S6 order swap.
5. Compatibility with the ORIGINAL reverse-order final
   E-supported restriction.

No claim of theta_EF=theta_FE, det theta=1 or a completed
graded E/F↔F/E determinant insertion comparison is made.
All sources remain UNCOMPILED by instruction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open ArithCoh.DRR.InsertionMaps ArithCoh.SerreLambda

namespace ArithCoh.DRR.Divisor

variable {K : Type} [Field K] [NumberField K]

/-- The actual geometric cokernel order-swap induces an
INTEGRAL O_K-linear equivalence on the unchanged original
S6 total quotient H0, with full inverse rather than a
generic-fibre-only rank identification. -/
def originalDoubleQuotientOrderH0Equiv
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N)) ≃ₗ[𝓞 K]
    TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C F E N)) :=
  LinearEquiv.ofBijective
    (originalDoubleQuotientCechSwap C E F N hN).H0map
    (commonCechTruncationMap_isQuasiIso C
      (originalDoubleSupportedQuotientSwap C E F N hN)).1

/-- This order equivalence is literally the H0 map of the
ORIGINAL sheaf cokernel order-swap, not a chosen comparison. -/
theorem originalDoubleQuotientOrderH0Equiv_apply
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N)
    (x : TwoTermH0 (commonCechTruncation C
      (originalDoubleSupportedQuotient C E F N))) :
    originalDoubleQuotientOrderH0Equiv C E F N hN x =
      (originalDoubleQuotientCechSwap C E F N hN).H0map x := rfl

/-- The E/F-to-F/E original cokernel order swap commutes on
ENTIRE integral S6 H0 with the true original N→Q_EF and
N→Q_FE quotient projections. No ambient H1 vanishing. -/
theorem originalDoubleQuotientOrderH0_projection
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientOrderH0Equiv C E F N hN).toLinearMap ∘ₗ
      (originalDoubleQuotientCechProjection C E F N).H0map =
      (originalDoubleQuotientCechProjection C F E N).H0map := by
  have h := congrArg
    (fun f : TwoTermHom (commonCechTruncation C N)
      (commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N)) => f.H0map)
    (originalDoubleQuotientCechSwap_projection C E F N hN)
  simpa only [TwoTermHom.H0map_comp] using h

/-- True original finite-compatible quotient order-swap between the
TWO CONCENTRATED H0_S6(Q_EF) and H0_S6(Q_FE) two-term
complexes used by the original finite extension producer. -/
def originalDoubleQuotientConcentratedOrderSwap
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    TwoTermHom
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N)))
      (ExtensionModel.quotientDifferential
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C F E N))) where
  f0 := (originalDoubleQuotientOrderH0Equiv C E F N hN).toLinearMap
  f1 := 0
  comm := by
    apply LinearMap.ext
    intro x
    exact Subsingleton.elim _ _

/-- This concentrated order swap is the SAME original
geometric S6 cokernel swap on full degree-zero cycles and
zero in the correct degree-one quotient. There is no
independent comparison scalar. -/
theorem originalDoubleQuotientConcentratedOrderSwap_augmentation
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (ExtensionModel.quotientToAmbient
      (dC := commonCechTruncation C
        (originalDoubleSupportedQuotient C F E N))).comp
      (originalDoubleQuotientConcentratedOrderSwap C E F N hN) =
    (originalDoubleQuotientCechSwap C E F N hN).comp
      (ExtensionModel.quotientToAmbient
        (dC := commonCechTruncation C
          (originalDoubleSupportedQuotient C E F N))) := by
  apply TwoTermHom.ext'
  · apply LinearMap.ext
    intro x
    apply Subtype.ext
    rfl
  · rfl

/-- The actual reverse-order E-supported quotient restriction,
after swapping total quotients, is the original E restriction
from Q_EF. This equality holds on the full ORIGINAL two-term
S6 complexes, not merely on classes. -/
theorem originalDoubleQuotientOrderSwap_toFirst
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (N : C.X.Modules) (hN : LocallyRankOne N) :
    (originalDoubleQuotientCechToLast C F E N).comp
      (originalDoubleQuotientCechSwap C E F N hN) =
    originalDoubleQuotientCechToFirst C E F N hN := by
  change
    (commonCechTruncationMap C
      (originalDoubleSupportedQuotientToLast C F E N)).comp
      (commonCechTruncationMap C
        (originalDoubleSupportedQuotientSwap C E F N hN).hom) =
    commonCechTruncationMap C
      (originalDoubleSupportedQuotientToFirst C E F N hN)
  rw [← commonCechTruncationMap_comp]
  rfl

end ArithCoh.DRR.Divisor
