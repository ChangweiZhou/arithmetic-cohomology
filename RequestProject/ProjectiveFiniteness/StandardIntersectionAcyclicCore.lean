module

public import RequestProject.ProjectiveFiniteness.AffineQuasicoherentAcyclicCore
public import RequestProject.PNCohomology.StandardCechCoverCore
public import RequestProject.PNCohomology.StandardAffineIntersectionsCore

/-! Original supported-cohomology receivers on the actual quotient sheaves and standard opens.
Verification status is recorded by source-bound receipts under verification/.
This source cut does not supply the positive-degree Cech comparison or finite models. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.SheafCoh ArithCoh.PNCoh

namespace ArithCoh.ProjectiveFiniteness
variable {R : Type} [CommRing R] {N : ℕ}
  (F : (space R N).Modules) [F.IsQuasicoherent]

/-- Every nonempty standard intersection is acyclic in all positive degrees
for any actual quasicoherent module. -/
theorem projective_Hq_stdInter_subsingleton {I : Finset (Fin (N + 1))} (hI : I.Nonempty)
    (q : ℕ) (hq : 0 < q) : Subsingleton (@Sheaf.H' _ _ _ _
      (abelianSheaf_hasExt (space R N).toTopCat) (modAb F) q (stdInter R N I) : AddCommGrpCat.{0}) :=
  affine_Hq_subsingleton_of_isQuasicoherent F (isAffineOpen_stdInter hI) q hq

/-- The acyclicity input to the already constructed generic Čech resolution. -/
theorem projective_acyclic : ∀ I : Finset (Fin (N + 1)), I.Nonempty →
    ∀ q, 0 < q → Subsingleton (@Sheaf.H' _ _ _ _
      (abelianSheaf_hasExt (space R N).toTopCat) (modAb F) q ((pnSys R N).O I) : AddCommGrpCat.{0}) :=
  fun _ hI q hq => projective_Hq_stdInter_subsingleton F hI q hq

end ArithCoh.ProjectiveFiniteness
