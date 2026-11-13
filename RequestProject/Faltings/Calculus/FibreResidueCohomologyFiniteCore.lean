module

public import RequestProject.Faltings.Calculus.ResidueFieldScalarsCore
public import RequestProject.ProjectiveFiniteness.ProjectiveCohomologyCore
public import Mathlib.RingTheory.Finiteness.Basic

/-! All-degree finiteness over the actual scheme residue field, using the checked
projective finite-presentation endpoint and closed-immersion transport.
The finite affine line-bundle atlas is retained as genuine geometric input.
This theorem does not assert higher-cohomology vanishing. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.ProjectiveFiniteness NumberField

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

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Cohomology of an actual line sheaf on the full vertical fibre is finite over
its actual residue field in every degree. The finite affine atlas is explicit;
separatedness follows from the original curve's proved properness. -/
theorem verticalFibre_cohomology_finite_over_residueField
    (C : ProjectiveFlatRelativeCurve K)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (M : (C.f.fiber (verticalFibreBasePrime v)).Modules)
    {𝔘 : FiniteAffineCover (C.f.fiber (verticalFibreBasePrime v))}
    (A : LineBundleAtlas M 𝔘) (q : ℕ) :
    Module.Finite (kappaV v) (HR (residueFieldAction C v) M q) := by
  let Xv := C.f.fiber (verticalFibreBasePrime v)
  let j := verticalFibreImmersion C v
  let i := j ≫ C.embedding
  let pκ := C.f.fiberToSpecResidueField (verticalFibreBasePrime v)
  haveI : IsClosedImmersion C.embedding := C.closed
  haveI : IsClosedImmersion i := by
    dsimp [i, j]
    infer_instance
  haveI : IsProper C.f := C.proper
  haveI : IsProper pκ := by
    change IsProper (pullback.snd C.f
      ((Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField
        (verticalFibreBasePrime v)))
    infer_instance
  haveI : Xv.IsSeparated := by
    constructor
    rw [← terminal.comp_from pκ]
    infer_instance
  let P := pushforward i M
  haveI : P.IsFinitePresentation :=
    verticalFibre_pushforward_isFinitePresentation C v M A
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom (structureMap (𝓞 K) C.dimension)) P q) :=
    projective_fp_sheaf_cohomology_finite (𝓞 K) C.dimension P q
  let φ := baseHom (j ≫ C.f)
  let ψ := residueFieldAction C v
  let π := residueReductionMap v
  let T := HR φ M q
  let e : HR (baseHom (structureMap (𝓞 K) C.dimension)) P q ≃ₗ[𝓞 K] T :=
    closedImmersion_sheafH_over_linearEquiv i M q (j ≫ C.f)
      (structureMap (𝓞 K) C.dimension) (by
        dsimp [i]
        rw [Category.assoc, C.overBase])
  haveI : Module.Finite (𝓞 K) T := Module.Finite.equiv e
  -- Keep the native O_K action, and reuse the native residue-field action on
  -- the definitionally identical actual sheaf-cohomology carrier.
  letI : Module (kappaV v) T :=
    inferInstanceAs (Module (kappaV v) (HR ψ M q))
  have hsmul (r : 𝓞 K) (x : T) : (π r) • x = r • x := by
    change H'map (baseAct ψ M (π r)) q ⊤ x =
      H'map (baseAct φ M r) q ⊤ x
    have hφ : ψ.comp π = φ := residueScalar_compat C v
    rw [← hφ]
    rfl
  -- Only this explicit scalar multiplication on the field is needed. No
  -- second global O_K-algebra structure on the scheme residue field is installed.
  letI : SMul (𝓞 K) (kappaV v) := ⟨fun r a => π r * a⟩
  letI : IsScalarTower (𝓞 K) (kappaV v) T :=
    { smul_assoc := fun r a x => by
        change (π r * a) • x = r • (a • x)
        rw [mul_smul, hsmul] }
  exact Module.Finite.of_restrictScalars_finite (𝓞 K) (kappaV v) T

end ArithCoh.Faltings.Calculus
