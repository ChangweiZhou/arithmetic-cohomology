import RequestProject.Archimedean.H1BaseChange.AffineChartTensorSections

/-! The original coefficient-module restriction map, linear for the actual
base structure-map actions. This is the module analogue of the checked ring
restriction algebra homomorphism. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
namespace ArithCoh.Archimedean.H1BaseChange
variable {R : Type} [CommRing R] {X : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (N : X.Modules)

/-- Actual restriction of coefficient sections, with the original base action. -/
def baseLinearSectionRestriction {V U : X.Opens} (hVU : V ≤ U) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module R Γ(N, V) := Module.compHom _ (algebraMap R Γ(X, V))
    Γ(N, U) →ₗ[R] Γ(N, V) := by
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra V
  letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module R Γ(N, V) := Module.compHom _ (algebraMap R Γ(X, V))
  refine { (N.presheaf.map (homOfLE hVU).op).hom with map_smul' := ?_ }
  intro r s
  change N.presheaf.map (homOfLE hVU).op ((algebraMap R Γ(X, U) r) • s) =
    (algebraMap R Γ(X, V) r) • N.presheaf.map (homOfLE hVU).op s
  rw [N.map_smul]
  exact congrArg (fun c => c • N.presheaf.map (homOfLE hVU).op s)
    ((affineSectionRestrictionAlgHom f hVU).commutes r)

/-- No new restriction is chosen: the underlying map is literally the
original presheaf restriction. -/
theorem baseLinearSectionRestriction_apply {V U : X.Opens} (hVU : V ≤ U)
    (s : Γ(N, U)) :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra V
    letI : Module R Γ(N, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module R Γ(N, V) := Module.compHom _ (algebraMap R Γ(X, V))
    baseLinearSectionRestriction f N hVU s = N.presheaf.map (homOfLE hVU).op s := by
  intros
  rfl

end ArithCoh.Archimedean.H1BaseChange
