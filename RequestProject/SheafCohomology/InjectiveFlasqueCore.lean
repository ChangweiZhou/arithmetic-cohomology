module

public import RequestProject.SheafCohomology.CechCriterionCore
public import RequestProject.SheafCohomology.FlasqueCore

/-! Original Cech exactness foundations retained on the actual cochains and sheaf restrictions.
Verification status is recorded in source-bound receipts under verification/.
No affine derived-cohomology, positive Cech comparison or finite-model conclusion is asserted here. -/

@[expose] public section
noncomputable section
universe u
namespace ArithCoh.SheafCoh
open CategoryTheory Opposite TopologicalSpace Limits
variable {X : TopCat.{u}}

end ArithCoh.SheafCoh
