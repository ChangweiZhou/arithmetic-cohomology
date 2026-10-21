import FaltingsRiemannRochBaseChange
import RequestProject.ClosedImmersion.ProjectiveLinePushforwardCore
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/- Narrow unchanged arithmetic-curve declarations from accepted
868295142f2171d99ca747acc42b32e15d655e9b ProjectivePushforward.lean.
Only imports are narrowed to already-built qualified Core owners.
SOURCE ONLY, not compiled. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves ArithCoh.Projective
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)

/-- Separatedness of the actual arithmetic curve follows from its projective embedding. -/
theorem arithmeticCurve_isSeparated : C.X.IsSeparated := by
  haveI := C.proper
  constructor
  rw [← terminal.comp_from C.f]
  infer_instance

/-- Quasi-compactness of the actual arithmetic curve follows from properness over the affine base. -/
theorem arithmeticCurve_compactSpace : CompactSpace C.X := by
  haveI := C.proper
  exact QuasiCompact.compactSpace_of_compactSpace C.f

/-- Actual coherent pushforward for a line bundle on the given arithmetic curve. -/
theorem arithmeticCurve_pushforward_isFinitePresentation
    (L : C.X.Modules) {𝔘 : FiniteAffineCover C.X} (A : LineBundleAtlas L 𝔘) :
    SheafOfModules.IsFinitePresentation ((Scheme.Modules.pushforward C.embedding).obj L) := by
  haveI := C.closed
  haveI := arithmeticCurve_isSeparated C
  exact projective_pushforward_isFinitePresentation C.embedding L A

/-- Coherence from pointwise genuine rank-one frames, with finiteness of the atlas derived. -/
theorem arithmeticCurve_pushforward_isFinitePresentation_of_localFrames
    (L : C.X.Modules)
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    SheafOfModules.IsFinitePresentation ((Scheme.Modules.pushforward C.embedding).obj L) := by
  haveI := arithmeticCurve_compactSpace C
  obtain ⟨𝔘, ⟨A⟩⟩ := exists_finiteAffineAtlas L hL
  exact arithmeticCurve_pushforward_isFinitePresentation C L A


/-- All-degree arithmetic cohomology transport uses the specified actual structure map. -/
def arithmeticCurve_sheafH_linearEquiv (L : C.X.Modules) (q : ℕ) :
    HR (baseHom (structureMap (𝓞 K) C.dimension)) (pushforward C.embedding L) q ≃ₗ[𝓞 K]
      HR (baseHom C.f) L q := by
  haveI := C.closed
  exact closedImmersion_sheafH_over_linearEquiv C.embedding L q C.f
    (structureMap (𝓞 K) C.dimension) C.overBase


end ArithCoh.ClosedImmersion

