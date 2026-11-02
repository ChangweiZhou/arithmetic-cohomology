import RequestProject.Faltings.OriginalHaarPointFrames
import FaltingsRRVerticalOwnCoordinateDeterminant

/-! The original vertical cohomology arrow in the exact arithmetic chi frames.
This file evaluates its scalar extension, not an independently chosen complex
map. Identifying this conjugate with the original complex sheaf arrow remains
the original naturality application. No metric isometry is assumed. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
elab "verticalFrameMarker " msg:str : command => do
  let err ← IO.getStderr
  err.putStrLn msg.getString
  err.flush
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion
open scoped TensorProduct Classical
local macro "verticalFrameCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameGeneric%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericOriginalIso
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMatrix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalOwnCoordinateDeterminant
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameMap%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalGenericMapReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFrameChange%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsImageRowBaseChange
    `ArithCoh.Faltings.RiemannRochConstruction.imageDensity_topDetVector_change)
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "M" => originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
local notation "hM" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim x v hx N hN
local notation "g" q:arg => (verticalFrameGeneric% verticalOriginalGenericIso)
  C hregular hdim x v hx N hN q
local notation "bA" q:arg => (verticalFrameMatrix% verticalOwnLowerBasis)
  C hregular hdim x v hx N hN q
local notation "bB" q:arg => (verticalFrameCoordinates% originalHRBasis) C M hM q
local notation "D" q:arg => (verticalFrameMatrix% verticalOwnMatrix)
  C hregular hdim x v hx N hN q
local notation "eA" q:arg => originalHaarPointScalarExtension C N hN σ q
local notation "eB" q:arg => originalHaarPointScalarExtension C M hM σ q

verticalFrameMarker "VERTICAL FRAME: reached exact original cohomology-map definition"

/-- The same original arithmetic cohomology arrow, extended through the
already checked original Hq comparison. The complex sheaf-arrow equality is
not silently supplied by this definition. -/
def originalVerticalHaarPointMap (q : Fin 2) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointH C σ (complexLine C σ N) q ≃ₗ[ℂ] pointH C σ (complexLine C σ M) q := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact (eA q).symm.trans ((LinearEquiv.baseChange K ℂ _ _ (g q)).trans (eB q))


verticalFrameMarker "VERTICAL FRAME: exact original cohomology-map definition complete"
#print axioms originalVerticalHaarPointMap
end ArithCoh.Faltings.RiemannRochConstruction
