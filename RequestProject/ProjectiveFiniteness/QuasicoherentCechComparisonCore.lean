module

public import RequestProject.ProjectiveFiniteness.StandardIntersectionAcyclicCore
public import RequestProject.PNCohomology.CechDerivedComparisonCore

/-! Original quasicoherent projective Cech comparison, reusing accepted actual
standard-intersection acyclicity and the genuine Cech-to-derived class map.
This candidate is source-only until its exact donor closure and gate are reviewed. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.CechRes ArithCoh.PNCoh
namespace ArithCoh.ProjectiveFiniteness
variable {R : Type} [CommRing R] {N : ℕ} (F : (space R N).Modules)

/-- The original generic Čech-to-derived map on the canonical standard cover. -/
abbrev projectiveCechClass (m : ℕ)
    (c : (sys (modAb F) (pnSys R N)).Cochain)
    (hc : (sys (modAb F) (pnSys R N)).Conc (m + 2) c)
    (hdc : (sys (modAb F) (pnSys R N)).d c = 0) : (@Sheaf.H' _ _ _ _ (abelianSheaf_hasExt (space R N).toTopCat)
      (modAb F) (m + 1) ⊤ : AddCommGrpCat.{0}) :=
  cechClass (pnSys R N) pnSys_cov m c hc hdc

variable [F.IsQuasicoherent]

/-- Every actual positive-degree cohomology class is represented by a cocycle
in the existing finite standard-cover Čech complex. -/
theorem projective_cechClass_surjective (m : ℕ) (x : (@Sheaf.H' _ _ _ _ (abelianSheaf_hasExt (space R N).toTopCat)
      (modAb F) (m + 1) ⊤ : AddCommGrpCat.{0})) :
    ∃ (c : (sys (modAb F) (pnSys R N)).Cochain)
      (hc : (sys (modAb F) (pnSys R N)).Conc (m + 2) c)
      (hdc : (sys (modAb F) (pnSys R N)).d c = 0),
      projectiveCechClass F m c hc hdc = x :=
  cechClass_surjective (projective_acyclic F) m x

/-- The generic Čech comparison identifies zero actual cohomology classes
with coboundaries, now for any quasicoherent module on projective space. -/
theorem projective_cechClass_eq_zero_iff (m : ℕ)
    (c : (sys (modAb F) (pnSys R N)).Cochain)
    (hc : (sys (modAb F) (pnSys R N)).Conc (m + 2) c)
    (hdc : (sys (modAb F) (pnSys R N)).d c = 0) :
    projectiveCechClass F m c hc hdc = 0 ↔
      ∃ b, (sys (modAb F) (pnSys R N)).Conc (m + 1) b ∧
        (sys (modAb F) (pnSys R N)).d b = c :=
  cechClass_eq_zero_iff (projective_acyclic F) m c hc hdc

/-- Exactness of the actual Čech cochains implies vanishing of actual derived
cohomology, with the same comparison as the twist specialization. -/
theorem projective_Hsucc_subsingleton_of_exactAt (m : ℕ)
    (hex : (sys (modAb F) (pnSys R N)).ExactAt (m + 1)) :
    Subsingleton ((@Sheaf.H' _ _ _ _ (abelianSheaf_hasExt (space R N).toTopCat)
      (modAb F) (m + 1) ⊤ : AddCommGrpCat.{0})) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, hc, hdc, rfl⟩ := projective_cechClass_surjective F m x
  exact (projective_cechClass_eq_zero_iff F m c hc hdc).2 (hex c hc hdc)

end ArithCoh.ProjectiveFiniteness
