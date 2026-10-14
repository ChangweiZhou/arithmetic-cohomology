module

public import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore

/-! Exact original CurveLine/omegaLine/omegaSquaredSheaf declarations moved from
three broad DRR facades. Bodies, namespaces and original carriers are unchanged.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.DRR.HorizontalIteration
variable {K : Type} [Field K] [NumberField K]

/-- A genuine line bundle, together with its local rank-one proof. -/
structure CurveLine (C : ProjectiveFlatRelativeCurve K) where
  sheaf : C.X.Modules
  rankOne : LocallyRankOne sheaf

def omegaLine (C : LCIProjectiveFlatRelativeCurve K) : CurveLine C.toProjectiveFlatRelativeCurve :=
  ⟨omegaAdj C, omegaAdj_locallyRankOne C⟩

end ArithCoh.DRR.HorizontalIteration

namespace ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.DRR.HorizontalIteration
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)

/-- The ORIGINAL relative dualizing sheaf squared, not a new
abstract determinant or a formal variable representing omega². -/
def omegaSquaredSheaf : C.X.Modules :=
  sheafTensor (omegaLine C).sheaf (omegaLine C).sheaf

/-- The actual original tensor product is invertible, by the proved
sheaf tensor local-frame construction. -/
theorem omegaSquared_locallyRankOne :
    LocallyRankOne (omegaSquaredSheaf C) :=
  sheafTensor_locallyRankOne (omegaLine C).sheaf (omegaLine C).sheaf
    (omegaLine C).rankOne (omegaLine C).rankOne

end ArithCoh.DRR.MumfordCanonicalDivisor
