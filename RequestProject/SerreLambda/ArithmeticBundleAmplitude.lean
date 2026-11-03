import RequestProject.SerreLambda.ArithmeticQuasicoherentAmplitude
import RequestProject.RelativeCanonical.ModuleRankFrames

/-! Actual finite-rank bundle coefficients for the original arithmetic surface.
The input consists of genuine restriction isomorphisms to finite free sheaves,
with rank allowed to vary locally. Existing over-open transport and finite free
presentations produce finite presentation and quasicoherence. Cohomology
finiteness and its perfect-model/determinant attachment remain separate. -/
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion
namespace ArithCoh.SerreLambda
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (F : C.X.Modules)

/-- Local finite-free data are actual sheaf restriction isomorphisms on the
original surface, not independent projective modules over the base ring. -/
def ArithmeticBundleFrames : Prop :=
  ∀ x : C.X, ∃ (U : C.X.Opens) (n : ℕ), x ∈ U ∧
    Nonempty (F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))

/-- Original finite-rank bundle frames supply genuine finite local presentations. -/
theorem arithmeticBundle_isFinitePresentation (hF : ArithmeticBundleFrames C F) :
    F.IsFinitePresentation := by
  classical
  choose U n hx t using hF
  let D : SheafOfModules.QuasicoherentData F := {
    I := C.X
    X := U
    coversTop := (Opens.coversTop_iff (V := U)).mpr (by
      apply top_unique
      intro x _
      exact Opens.mem_iSup.mpr ⟨x, hx x⟩)
    presentation x := SheafOfModules.Presentation.of_isIso
      (overFreeIsoOfRestrictIso (Classical.choice (t x))).inv
      (SheafOfModules.presentationFree (R := C.X.ringCatSheaf.over (U x)) (Fin (n x))) }
  haveI : D.IsFinitePresentation := {
    isFinite_presentation x := by
      dsimp [D]
      infer_instance }
  constructor
  exact ⟨D, inferInstance⟩

/-- Quasicoherence is produced by the actual finite local presentations. -/
theorem arithmeticBundle_isQuasicoherent (hF : ArithmeticBundleFrames C F) :
    F.IsQuasicoherent := by
  haveI := arithmeticBundle_isFinitePresentation C F hF
  infer_instance

/-- Higher-rank actual bundle coefficients have vanishing original cohomology
in every degree q>=2. No cohomology or perfect-model premise is supplied. -/
theorem arithmeticBundle_HR_subsingleton (hF : ArithmeticBundleFrames C F)
    (q : ℕ) (hq : 2 ≤ q) :
    Subsingleton (ArithCoh.Curves.HR (ArithCoh.Curves.baseHom C.f) F q) := by
  haveI := arithmeticBundle_isQuasicoherent C F hF
  exact arithmetic_quasicoherent_HR_subsingleton C F q hq

end ArithCoh.SerreLambda
