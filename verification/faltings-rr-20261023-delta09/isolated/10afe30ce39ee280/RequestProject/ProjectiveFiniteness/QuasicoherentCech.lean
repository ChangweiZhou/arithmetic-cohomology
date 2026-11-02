module

public import RequestProject.ProjectiveFiniteness.AffineQuasicoherent
public import RequestProject.PNCohomology.PNCover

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


/-- The original generic Čech-to-derived map on the canonical standard cover. -/
abbrev projectiveCechClass (m : ℕ)
    (c : (sys (modAb F) (pnSys R N)).Cochain)
    (hc : (sys (modAb F) (pnSys R N)).Conc (m + 2) c)
    (hdc : (sys (modAb F) (pnSys R N)).d c = 0) : (modAb F).H' (m + 1) ⊤ :=
  cechClass (pnSys R N) pnSys_cov m c hc hdc

variable [F.IsQuasicoherent]


/-- Quasicoherent modules localize on every nonempty standard intersection. -/
theorem projective_localizesOn_stdInter {I : Finset (Fin (N + 1))} (hI : I.Nonempty) :
    ArithCoh.Projective.LocalizesOn F (stdInter R N I) :=
  localizesOn_of_isQuasicoherent F (isAffineOpen_stdInter hI)


/-- Every nonempty standard intersection is acyclic in all positive degrees
for any actual quasicoherent module. -/
theorem projective_Hq_stdInter_subsingleton {I : Finset (Fin (N + 1))} (hI : I.Nonempty)
    (q : ℕ) (hq : 0 < q) : Subsingleton ((modAb F).H' q (stdInter R N I)) :=
  affine_Hq_subsingleton_of_isQuasicoherent F (isAffineOpen_stdInter hI) q hq


/-- The acyclicity input to the already constructed generic Čech resolution. -/
theorem projective_acyclic : ∀ I : Finset (Fin (N + 1)), I.Nonempty →
    ∀ q, 0 < q → Subsingleton ((modAb F).H' q ((pnSys R N).O I)) :=
  fun _ hI q hq => projective_Hq_stdInter_subsingleton F hI q hq


/-- Every actual positive-degree cohomology class is represented by a cocycle
in the existing finite standard-cover Čech complex. -/
theorem projective_cechClass_surjective (m : ℕ) (x : (modAb F).H' (m + 1) ⊤) :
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
    Subsingleton ((modAb F).H' (m + 1) ⊤) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨c, hc, hdc, rfl⟩ := projective_cechClass_surjective F m x
  exact (projective_cechClass_eq_zero_iff F m c hc hdc).2 (hex c hc hdc)

end ArithCoh.ProjectiveFiniteness

