module

public import RequestProject.ProjectiveFiniteness.ProjectiveCohomology
public import RequestProject.ClosedImmersion.ProjectivePushforward

/-! C7 for genuine arithmetic curves and invertible sheaves with actual local frames. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
open CategoryTheory AlgebraicGeometry NumberField
open ArithCoh.Projective ArithCoh.Curves ArithCoh.ClosedImmersion
namespace ArithCoh.ProjectiveFiniteness
variable {K : Type} [Field K] [NumberField K] (C : ProjectiveFlatRelativeCurve K)
  (L : C.X.Modules)

/-- C7 in every degree, with no cohomology-finiteness assumption. -/
theorem arithmeticCurve_Hq_finite
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U))
    (q : ℕ) : Module.Finite (𝓞 K) (HR (baseHom C.f) L q) := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  haveI := projective_fp_sheaf_cohomology_finite (𝓞 K) C.dimension
    ((Scheme.Modules.pushforward C.embedding).obj L) q
  exact Module.Finite.equiv (arithmeticCurve_sheafH_linearEquiv C L q)

/-- Degree-zero C7, derived from genuine geometry. -/
theorem arithmeticCurve_H0_finite
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) L 0) := arithmeticCurve_Hq_finite C L hL 0

/-- Degree-one C7, retaining possible torsion. -/
theorem arithmeticCurve_H1_finite
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    Module.Finite (𝓞 K) (HR (baseHom C.f) L 1) := arithmeticCurve_Hq_finite C L hL 1

/-- An actual finite rank-one atlas supplies the pointwise local-frame condition. -/
theorem localFrames_of_atlas {𝔘 : FiniteAffineCover C.X} (A : LineBundleAtlas L 𝔘) :
    ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U) := by
  intro x
  have hx : x ∈ iSup 𝔘.U := by rw [𝔘.covers]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  exact ⟨𝔘.U i, hi, ⟨A i⟩⟩

end ArithCoh.ProjectiveFiniteness
