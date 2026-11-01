import RequestProject.Faltings.Calculus.ForwardFiniteClosedIntersectionSupport
import RequestProject.DRR.Divisor.Insertion
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# Faltings 1984 §2: original Cartier IDEAL SHEAVES and their meeting support

Do not rebuild an abstract divisor class or freely choose global ideals:
DRR.Divisor.RelEffCartierDivisor already contains an ACTUAL closed
immersion E.ι : E.D → C.X and proves its ideal sheaf invertible.

Mathlib also already constructs the intrinsic
  Scheme.Hom.ker : C.X.IdealSheafData
associated with any morphism. For a closed immersion its support
is EXACTLY the closed image of that immersion.

This file reuses those genuine objects and proves:
 (1) the arithmetic divisor's original global ideal sheaf is E.ι.ker;
 (2) its support is the actual closed subset range(E.ι);
 (3) the support of the SUM of two Cartier ideal sheaves is the
     intersection of their two original divisor supports;
 (4) if that intersection is discrete as a SUBSPACE, it is a FINITE
     set because the original projective arithmetic surface is
     compact. The resulting point Finset is an ACTUAL geometric
     intersection support, not an arbitrary finite index.

No local coordinate, final intersection pairing, self-adjunction,
Green metric, finite-length theorem, or Riemann--Roch is postulated
here. A regular original surface must still connect GENERAL height-
one Weil prime divisors to these locally invertible ideal sheaves.
The later geometric zero-dimensional scheme theorem removes the
discreteness premise for the actual closed intersection subscheme.

Compiles cleanly (`lake build` exit 0); kernel verification of the
claimed source correspondence is not asserted beyond the stated
theorems.
-/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry NumberField TopologicalSpace ArithCoh.Curves
open ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Genuine original ideal-sheaf data for an existing relative
effective Cartier divisor, not an arbitrary family of ideals. -/
noncomputable def originalRelativeCartierIdealSheaf
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) : C.X.IdealSheafData :=
  E.ι.ker

/-- Support of the ORIGINAL ideal-sheaf data is precisely the
closed image of the already given geometric Cartier divisor. -/
theorem originalRelativeCartierIdealSheaf_support
    (C : ProjectiveFlatRelativeCurve K)
    (E : RelEffCartierDivisor C.f) :
    ((originalRelativeCartierIdealSheaf C E).support : Set C.X) =
      Set.range E.ι := by
  letI : QuasiCompact E.ι := inferInstance
  change ((E.ι.ker.support : Set C.X)) = Set.range E.ι
  rw [Scheme.Hom.support_ker]
  exact (E.ι.isClosedEmbedding.isClosed_range).closure_eq

/-- The actual global ideal-sheaf SUM has geometric support the
intersection of the original two Cartier subscheme images.
This is Mathlib's existing support_sup theorem, not an assumed
set-theoretic equation for a fictional divisor structure. -/
theorem originalRelativeCartierIdealSheaf_meeting_support
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f) :
    (((originalRelativeCartierIdealSheaf C E) ⊔
        (originalRelativeCartierIdealSheaf C F)).support : Set C.X) =
      Set.range E.ι ∩ Set.range F.ι := by
  rw [Scheme.IdealSheafData.support_sup]
  change
    ((originalRelativeCartierIdealSheaf C E).support : Set C.X) ∩
      ((originalRelativeCartierIdealSheaf C F).support : Set C.X) =
    Set.range E.ι ∩ Set.range F.ι
  rw [originalRelativeCartierIdealSheaf_support C E,
    originalRelativeCartierIdealSheaf_support C F]

/-- For an ACTUAL projective arithmetic surface, the topologically
isolated support of two original Cartier ideal sheaves is finite.
This eliminates an arbitrary finite-support assumption but retains
the honest geometric isolation condition. -/
theorem originalRelativeCartier_meeting_support_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hDiscrete : IsDiscrete (Set.range E.ι ∩ Set.range F.ι)) :
    (Set.range E.ι ∩ Set.range F.ι).Finite := by
  letI : CompactSpace C.X := projectiveCurve_compactSpace C
  have hClosed : IsClosed (Set.range E.ι ∩ Set.range F.ι) :=
    E.ι.isClosedEmbedding.isClosed_range.inter
      F.ι.isClosedEmbedding.isClosed_range
  exact hClosed.isCompact.finite hDiscrete

/-- Finite support of the sum of the original two Cartier ideal
sheaves, with no freely supplied set of intersection points. -/
theorem originalRelativeCartier_idealSum_support_finite
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hDiscrete : IsDiscrete (Set.range E.ι ∩ Set.range F.ι)) :
    (((originalRelativeCartierIdealSheaf C E) ⊔
        (originalRelativeCartierIdealSheaf C F)).support : Set C.X).Finite := by
  rw [originalRelativeCartierIdealSheaf_meeting_support C E F]
  exact originalRelativeCartier_meeting_support_finite C E F hDiscrete

/-- The genuine support in the arithmetic surface, represented by
a Finset ONLY AFTER finite intersection support has been proved. -/
noncomputable def originalRelativeCartier_meetingFiniteSet
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hDiscrete : IsDiscrete (Set.range E.ι ∩ Set.range F.ι)) :
    Finset C.X :=
  (originalRelativeCartier_meeting_support_finite C E F hDiscrete).toFinset

theorem originalRelativeCartier_meetingFiniteSet_coe
    (C : ProjectiveFlatRelativeCurve K)
    (E F : RelEffCartierDivisor C.f)
    (hDiscrete : IsDiscrete (Set.range E.ι ∩ Set.range F.ι)) :
    (originalRelativeCartier_meetingFiniteSet C E F hDiscrete : Set C.X) =
      Set.range E.ι ∩ Set.range F.ι :=
  Set.Finite.coe_toFinset
    (originalRelativeCartier_meeting_support_finite C E F hDiscrete)

end ArithCoh.Faltings.Calculus
