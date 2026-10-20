import ActualNonarchPrimeStripProcession
import ActualNativeCategoryReconstruction

/-!
# The actual FULL original procession and ALL native arithmetic realization fibers

IUT I Definition4.10, Proposition6.9(ii); III3.11(i)(Ind1),
Proposition1.2(vi); AbsTopIII Proposition5.8(i),(ii).
The original D determines every selected completion and every full
category-equivalence class in the procession. A lift retains the entire
actual topological Galois map and every native unit/log realization.
The exact genuine upstream reconstruction input supplies nonemptiness;
no desired Theta-family comparison or numerical bound occurs here.

This is the finite-place portion. Arch TM^> components are not replaced
by these actual Galois categories.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualInitialThetaInd1Procession

open CategoryTheory
open ActualNonarchPrimeStrip ActualNonarchPrimeStripProcession
open ActualNativeCategoryReconstruction ActualTautologicalLogFrobenioid

variable {AG : Iut.AnabelianGeometry.{u}} {TG : Iut.TemperedGeometry AG}
variable (D : Iut.InitialThetaData AG TG)
variable (nativeLog : ∀ p : Nat.Primes, NativeLogarithm p)

/-- EXACT earlier native reconstruction input at each ORIGINAL selected local field. -/
abbrev NativeReconstruction := ∀ w : Index D,
  Reconstruction (prime D w) (nativeLog (prime D w)) (localField D w)

/-- Keep EVERY native lift of EVERY full source procession Ind1 choice. -/
structure Lift {n : ℕ} (e : Ind1Choice D (nativeProcession D n)) where
  component : ∀ k j w, Realization (prime D w) (nativeLog (prime D w)) (localField D w)
    (e.arithmetic k j w)

/-- No category automorphism is lost: every full Ind1 choice has actual arithmetic lifts. -/
theorem lift_nonempty (R : NativeReconstruction D nativeLog)
    {n : ℕ} (e : Ind1Choice D (nativeProcession D n)) : Nonempty (Lift D nativeLog e) := by
  classical
  exact ⟨⟨fun k j w => (realization_nonempty _ _ _ (R w) (e.arithmetic k j w)).some⟩⟩

/-- The ENTIRE source possible-choice family, not a chosen inverse cancellation. -/
abbrev Choices (n : ℕ) := Σ e : Ind1Choice D (nativeProcession D n), Lift D nativeLog e

/-- Every arbitrary family of source category classes/permutations is present. -/
theorem all_classes_present (R : NativeReconstruction D nativeLog) (n : ℕ)
    (permutation : ∀ k : Fin n, Fin (k.val + 1) ≃ Fin (k.val + 1))
    (arithmetic : ∀ k : Fin n, ∀ j : Fin (k.val + 1), native D ⟶ native D) :
    ∃ E : Choices D nativeLog n,
      E.1 = nativeInd1Choice D n permutation arithmetic := by
  obtain ⟨l⟩ := lift_nonempty D nativeLog R (nativeInd1Choice D n permutation arithmetic)
  exact ⟨⟨_,l⟩,rfl⟩

end Iut.SourceFaithful.ActualInitialThetaInd1Procession

-- Declaration-local axiom audit.
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Procession.NativeReconstruction
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Procession.Lift
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Procession.lift_nonempty
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Procession.Choices
#print axioms Iut.SourceFaithful.ActualInitialThetaInd1Procession.all_classes_present
