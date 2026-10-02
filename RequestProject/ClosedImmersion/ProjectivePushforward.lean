module
public import RequestProject.ClosedImmersion.GlobalCoherence
public import RequestProject.ClosedImmersion.ProjectiveChartModules
public import RequestProject.ClosedImmersion.DerivedTransport
public import RequestProject.ClosedImmersion.FiniteLineBundleAtlas

/-! Closed-immersion pushforward on the one canonical projective-space implementation. -/
@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local instance (X : Scheme.{u}) :
    HasSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := _root_.Opens.grothendieckTopology X) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  CategoryTheory.instHasSheafifyOfPreservesLimitsForgetOfHasFiniteLimitsOfSmallOppositeCover
    (J := (_root_.Opens.grothendieckTopology X).over U) (D := AddCommGrpCat.{u})

local instance (X : Scheme.{u}) :
    HasWeakSheafify (_root_.Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

local instance (X : Scheme.{u}) (U : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over U) AddCommGrpCat.{u} :=
  HasSheafify.isRightAdjoint

namespace ArithCoh.ClosedImmersion
open ArithCoh.Curves ArithCoh.Projective
variable {R : Type} [CommRing R] [IsNoetherianRing R] {N : ℕ}
  {X : Scheme} [X.IsSeparated] (i : X ⟶ space R N) [IsClosedImmersion i]
  (L : X.Modules) {𝔘 : FiniteAffineCover X} (A : LineBundleAtlas L 𝔘)

include A in
/-- CI5/CI6 for the canonical projective target and a genuinely locally free line bundle. -/
theorem projective_pushforward_isFinitePresentation :
    SheafOfModules.IsFinitePresentation ((Scheme.Modules.pushforward i).obj L) := by
  haveI := projectiveSpace_isLocallyNoetherian R N
  exact closedImmersion_pushforward_isFinitePresentation i L A

omit [IsNoetherianRing R] in
include A in
/-- The canonical projective direct image is also quasicoherent. -/
theorem projective_pushforward_isQuasicoherent :
    ((Scheme.Modules.pushforward i).obj L).IsQuasicoherent :=
  closedImmersion_pushforward_isQuasicoherent i L A

section ArithmeticCurve
open NumberField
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

/-- Actual quasicoherence follows for the same pointwise locally free arithmetic input. -/
theorem arithmeticCurve_pushforward_isQuasicoherent_of_localFrames
    (L : C.X.Modules)
    (hL : ∀ x : C.X, ∃ U : C.X.Opens, x ∈ U ∧ Nonempty (ModuleTrivialOn L U)) :
    ((Scheme.Modules.pushforward C.embedding).obj L).IsQuasicoherent := by
  haveI := arithmeticCurve_pushforward_isFinitePresentation_of_localFrames C L hL
  infer_instance

/-- All-degree arithmetic cohomology transport uses the specified actual structure map. -/
def arithmeticCurve_sheafH_linearEquiv (L : C.X.Modules) (q : ℕ) :
    HR (baseHom (structureMap (𝓞 K) C.dimension)) (pushforward C.embedding L) q ≃ₗ[𝓞 K]
      HR (baseHom C.f) L q := by
  haveI := C.closed
  exact closedImmersion_sheafH_over_linearEquiv C.embedding L q C.f
    (structureMap (𝓞 K) C.dimension) C.overBase

end ArithmeticCurve

end ArithCoh.ClosedImmersion
