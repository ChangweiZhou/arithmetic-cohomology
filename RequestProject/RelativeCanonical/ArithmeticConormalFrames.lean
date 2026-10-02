module
public import RequestProject.RelativeCanonical.ArithmeticIdealCoherence
public import RequestProject.RelativeCanonical.GlobalConormalCharts

/-! The actual global conormal of an lci arithmetic surface is finite locally
free of precisely the prescribed codimension, with equation-normalized frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
namespace ArithCoh.RelativeCanonical
variable {K : Type} [Field K] [NumberField K]

def LocallyFreeRank {X : Scheme.{0}} (F : X.Modules) (r : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin r))

/-- Actual global conormal frames; every helper quasicoherence premise is discharged. -/
def arithmeticConormalFrame (C : LCIProjectiveFlatRelativeCurve K)
    (j : C.regularImmersion.ι) :
    (immersionConormalSheaf C.embedding).restrict (C.embedding ⁻¹ᵁ C.regularImmersion.U j).ι ≅
      SheafOfModules.free
        (R := (C.embedding ⁻¹ᵁ C.regularImmersion.U j).toScheme.ringCatSheaf) (Fin C.codimension) := by
  letI := C.closed
  haveI := arithmeticIdeal_isQuasicoherent C.toProjectiveFlatRelativeCurve
  exact C.regularImmersion.globalConormalFrame j

/-- The actual conormal sheaf is finite locally free, with no freeness conclusion assumed. -/
theorem arithmeticConormal_locallyFree (C : LCIProjectiveFlatRelativeCurve K) :
    LocallyFreeRank (immersionConormalSheaf C.embedding) C.codimension := by
  intro x
  have hx : x ∈ ⨆ j, C.embedding ⁻¹ᵁ C.regularImmersion.U j := by
    rw [C.regularImmersion.cover]
    trivial
  obtain ⟨j, hj⟩ := Opens.mem_iSup.mp hx
  exact ⟨_, hj, ⟨arithmeticConormalFrame C j⟩⟩

/-- The recorded geometric codimension really equals N−1. -/
theorem arithmeticConormal_rank (C : LCIProjectiveFlatRelativeCurve K) :
    C.codimension = C.dimension - 1 := by
  rw [← C.codimension_add_one]
  simp

end ArithCoh.RelativeCanonical
