module

public import RequestProject.Faltings.Calculus.ResidueFieldScalarsCore
public import RequestProject.Faltings.Calculus.OriginalVerticalComponentProjectiveLineFP
public import RequestProject.ProjectiveFiniteness.ProjectiveCohomologyCore
public import Mathlib.RingTheory.Finiteness.Basic

/-! Actual original vertical-component cohomology is finite over the arithmetic
base residue field in every degree. Genuine local rank-one structure suffices:
the checked component finite-presentation endpoint constructs its finite atlas.
The base field is not identified with either the component's global constants
or its generic-point function field. No higher-cohomology vanishing is claimed. -/

@[expose] public section
noncomputable section
set_option synthInstance.maxHeartbeats 5000

universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.ClosedImmersion
open ArithCoh.Projective ArithCoh.ProjectiveFiniteness ArithCoh.RelativeCanonical NumberField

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

/-- All-degree finite-dimensional cohomology of a genuine line sheaf on the
literal original vertical component, over its actual arithmetic base residue
field. No finite-atlas, finite-function-field or vanishing hypothesis is added. -/
theorem originalVerticalComponent_cohomology_finite_over_baseResidueField
    (C : ProjectiveFlatRelativeCurve K)
    (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hx : C.f x.1 = originalFiniteBasePrime v)
    (L : (originalVerticalComponentScheme C x v hx).Modules)
    (hL : LocallyRankOne L) (q : ℕ) :
    Module.Finite (kappaV v)
      (HR (baseHom (originalVerticalComponentToResidueField C x v hx)) L q) := by
  let D := originalVerticalComponentScheme C x v hx
  let b := originalVerticalComponent_projectiveEmbedding C x v hx
  haveI : IsClosedImmersion b :=
    originalVerticalComponent_projectiveEmbedding_isClosed C x v hx
  let P := pushforward b L
  haveI : P.IsFinitePresentation :=
    originalVerticalComponent_anyLine_pushforward_isFinitePresentation C x v hx L hL
  haveI : Module.Finite (𝓞 K)
      (HR (baseHom (structureMap (𝓞 K) C.dimension)) P q) :=
    projective_fp_sheaf_cohomology_finite (𝓞 K) C.dimension P q
  let φ := baseHom (originalVerticalComponentImmersion C x v hx ≫ C.f)
  let ψ : kappaV v →+* Γ(D, ⊤) :=
    baseHom (originalVerticalComponentToResidueField C x v hx)
  let π := residueReductionMap v
  let T := HR φ L q
  let e : HR (baseHom (structureMap (𝓞 K) C.dimension)) P q ≃ₗ[𝓞 K] T :=
    closedImmersion_sheafH_over_linearEquiv b L q
      (originalVerticalComponentImmersion C x v hx ≫ C.f)
      (structureMap (𝓞 K) C.dimension)
      (originalVerticalComponent_projectiveEmbedding_overBase C x v hx)
  haveI : Module.Finite (𝓞 K) T := Module.Finite.equiv e
  -- The checked original over-base equation gives compatibility with the same
  -- reduction map; the two named finite-base points are definitionally equal.
  have hφ : ψ.comp π = φ := by
    dsimp [φ, ψ, π]
    rw [originalVerticalComponent_overBase,
      ArithCoh.Faltings.Calculus.baseHom_comp]
    rfl
  -- Preserve the native O_K action and reuse the actual base-residue action.
  letI : Module (kappaV v) T :=
    inferInstanceAs (Module (kappaV v) (HR ψ L q))
  have hsmul (r : 𝓞 K) (z : T) : (π r) • z = r • z := by
    change H'map (baseAct ψ L (π r)) q ⊤ z =
      H'map (baseAct φ L r) q ⊤ z
    rw [← hφ]
    rfl
  letI : SMul (𝓞 K) (kappaV v) := ⟨fun r a => π r * a⟩
  letI : IsScalarTower (𝓞 K) (kappaV v) T :=
    { smul_assoc := fun r a z => by
        change (π r * a) • z = r • (a • z)
        rw [mul_smul, hsmul] }
  exact Module.Finite.of_restrictScalars_finite (𝓞 K) (kappaV v) T

end ArithCoh.Faltings.Calculus
