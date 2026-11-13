module

public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.PNCohomology.PNCover
public import RequestProject.ProjectiveFiniteness.QuasicoherentCechComparisonCore
public import RequestProject.ProjectiveFiniteness.StandardIntersectionAcyclicCore

/-! The existing standard-cover Čech resolution computes the actual cohomology
of every quasicoherent module on the canonical projective space. No new Čech
complex or comparison map is introduced: all constructions below specialize the
existing generic resolution and its natural comparison. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Finset
open ArithCoh.Curves ArithCoh.Projective ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.CechRes ArithCoh.PNCoh

namespace ArithCoh.ProjectiveFiniteness
variable {R : Type} [CommRing R] {N : ℕ}
  (F : (space R N).Modules)

variable [F.IsQuasicoherent]

/-- Quasicoherent modules localize on every nonempty standard intersection. -/
theorem projective_localizesOn_stdInter {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    ArithCoh.Projective.LocalizesOn F (stdInter R N I) :=
  localizesOn_of_isQuasicoherent F (isAffineOpen_stdInter hI)

end ArithCoh.ProjectiveFiniteness
