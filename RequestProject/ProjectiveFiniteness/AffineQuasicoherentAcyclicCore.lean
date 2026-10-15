module

public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentLocalization
public import RequestProject.PNCohomology.AffineDerivedAcyclicCore
public import RequestProject.SheafCohomology.AbelianSheafExt

/-! Original supported-cohomology receivers on the actual quotient sheaves and standard opens.
Verification status is recorded by source-bound receipts under verification/.
This source cut does not supply the positive-degree Cech comparison or finite models. -/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Projective ArithCoh.SheafCoh ArithCoh.Curves ArithCoh.AffineAcyclic

namespace ArithCoh.ProjectiveFiniteness

local instance affineQuasicoherentEnoughInjectives (Y : Scheme.{u}) :
    EnoughInjectives (Sheaf (Opens.grothendieckTopology Y.toTopCat) AddCommGrpCat.{u}) :=
  abelianSheaf_enoughInjectives Y.toTopCat

variable {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]

/-- Actual sheaf cohomology of a quasicoherent module vanishes on any affine
open in every positive degree, without finite-generation assumptions. -/
theorem affine_Hq_subsingleton_of_isQuasicoherent {U : X.Opens} (hU : IsAffineOpen U)
    (q : ℕ) (hq : 0 < q) : Subsingleton (@Sheaf.H' _ _ _ _
      (abelianSheaf_hasExt X.toTopCat) (modAb F) q U : AddCommGrpCat.{u}) :=
  affine_Hq_subsingleton_of_localizesOn (hExt := abelianSheaf_hasExt X.toTopCat) hU (localizesOn_of_isQuasicoherent F hU) q hq

end ArithCoh.ProjectiveFiniteness
